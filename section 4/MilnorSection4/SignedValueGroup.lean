import MilnorSection4.OrderedPuiseux

/-!
# The signed value group of a convex valuation

The quotient of the nonzero leading terms by the positive residue classes retains the sign
and the valuation. Forgetting the sign gives a double cover of the unsigned value group.
-/

set_option autoImplicit false

noncomputable section

open GeneralizedEuler.Section2

namespace MotivicMilnor.Section4.SignedValueGroup

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  (O : ValuationSubring F) (hO : IsOrderConvex O)

/-- The positive residue classes in the leading-term group are the kernel of signed value. -/
def positiveResidueSubgroup : Subgroup (RV O) := (signedValueUnit O hO).ker

/-- The positive residue subgroup is normal because leading terms commute. -/
instance positiveResidueSubgroup_normal : (positiveResidueSubgroup O hO).Normal :=
  (signedValueUnit O hO).normal_ker

/-- The field order induces an order on the nonzero leading terms. -/
@[instance_reducible]
def rvOrder : LinearOrder (RV O) :=
  letI := rvLinearOrder O hO
  LinearOrder.lift' (WithZero.coe : RV O → RV0 O) WithZero.coe_injective

/-- A positive residue class is represented by a positive field unit of valuation one. -/
theorem mem_positiveResidueSubgroup_iff (t : RV O) :
    t ∈ positiveResidueSubgroup O hO ↔
      ∃ x : Fˣ, 0 < (x : F) ∧ O.valuation (x : F) = 1 ∧ rvUnit O x = t := by
  let _ := rvLinearOrder O hO
  change signedValueUnit O hO t = 1 ↔ _
  rw [signedValueUnit_eq_one_iff O hO]
  constructor
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective O.principalUnitGroup t
    rw [← rv_coe_unit, zero_lt_rv_iff O hO, unsignedValue_rv]
    exact fun hx => ⟨x, hx.1, hx.2, rfl⟩
  · rintro ⟨x, hx, hv, rfl⟩
    simpa only [← rv_coe_unit, zero_lt_rv_iff O hO, unsignedValue_rv] using And.intro hx hv

/-- The positive residue classes form an order-convex subset of the leading-term group. -/
theorem positiveResidueSubgroup_isConvex :
    letI := rvOrder O hO
    Set.OrdConnected (positiveResidueSubgroup O hO : Set (RV O)) := by
  refine (@Set.ordConnected_def (RV O) (rvOrder O hO).toPreorder _).mpr ?_
  intro s hs u hu t ht
  obtain ⟨x, hx, hvx, rfl⟩ := (mem_positiveResidueSubgroup_iff O hO s).mp hs
  obtain ⟨z, _, hvz, rfl⟩ := (mem_positiveResidueSubgroup_iff O hO u).mp hu
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective O.principalUnitGroup t
  have hxy : (rvLinearOrder O hO).le (rv O (x : F)) (rv O (y : F)) := by
    rw [rv_coe_unit, rv_coe_unit]
    exact ht.1
  have hyz : (rvLinearOrder O hO).le (rv O (y : F)) (rv O (z : F)) := by
    rw [rv_coe_unit, rv_coe_unit]
    exact ht.2
  rcases (rv_le_rv_iff O hO).mp hxy with hxy' | hxy'
  · rcases (rv_le_rv_iff O hO).mp hyz with hyz' | hyz'
    · have hy := hx.trans_le hxy'
      have hv₁ := valuation_le_of_nonneg_le O hO hx.le hxy'
      have hv₂ := valuation_le_of_nonneg_le O hO hy.le hyz'
      exact (mem_positiveResidueSubgroup_iff O hO _).mpr
        ⟨y, hy, (hv₂.trans_eq hvz).antisymm (hvx ▸ hv₁), rfl⟩
    · rw [rv_coe_unit, rv_coe_unit, WithZero.coe_inj] at hyz'
      rwa [hyz']
  · rw [rv_coe_unit, rv_coe_unit, WithZero.coe_inj] at hxy'
    rwa [← hxy']

/-- The signed value group is the quotient of the leading terms by the positive residue classes. -/
abbrev Gamma := RV O ⧸ positiveResidueSubgroup O hO

/-- The quotient map sends a nonzero leading term to its signed value. -/
def vrv : RV O →* Gamma O hO := QuotientGroup.mk' (positiveResidueSubgroup O hO)

/-- The signed valuation sends a field unit to the signed value of its leading term. -/
def signedVal : Fˣ →* Gamma O hO := (vrv O hO).comp (rvUnit O)

/-- The unsigned value of a signed value is obtained by forgetting its sign. -/
def toUnsigned : Gamma O hO →* O.ValueGroupˣ :=
  (signedToUnsignedValue O).comp (signedValueQuotientEquiv O hO).toMonoidHom

/-- The quotient map onto signed values is surjective. -/
theorem vrv_surjective : Function.Surjective (vrv O hO) :=
  QuotientGroup.mk'_surjective _

/-- The kernel of the quotient map consists of the positive residue classes. -/
theorem vrv_ker : (vrv O hO).ker = positiveResidueSubgroup O hO :=
  QuotientGroup.ker_mk' _

/-- Every signed value is the value of a field unit. -/
theorem signedVal_surjective : Function.Surjective (signedVal O hO) :=
  (vrv_surjective O hO).comp (QuotientGroup.mk'_surjective O.principalUnitGroup)

/-- The signed valuations of two field units agree exactly when their valuations and signs agree. -/
theorem signedVal_eq_iff (x y : Fˣ) :
    signedVal O hO x = signedVal O hO y ↔
      O.valuation (x : F) = O.valuation (y : F) ∧ (0 < (x : F) ↔ 0 < (y : F)) := by
  let e := signedValueQuotientEquiv O hO
  have he : e (signedVal O hO x) = e (signedVal O hO y) ↔
      signedVal O hO x = signedVal O hO y := ⟨fun h => e.injective h, congrArg e⟩
  rw [← he]
  change (Units.map (signHom (α := F)).toMonoidHom x,
      Units.map O.valuation.toMonoidHom x) =
    (Units.map (signHom (α := F)).toMonoidHom y,
      Units.map O.valuation.toMonoidHom y) ↔ _
  rw [Prod.mk.injEq, ← Units.val_inj, ← Units.val_inj, and_comm]
  change (_ ∧ SignType.sign (x : F) = SignType.sign (y : F)) ↔ _
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    rw [← sign_eq_one_iff, ← sign_eq_one_iff, h]
  · intro h
    by_cases hx : 0 < (x : F)
    · rw [sign_pos hx, sign_pos (h.mp hx)]
    · have hy := fun hy => hx (h.mpr hy)
      rw [sign_neg (lt_of_le_of_ne (le_of_not_gt hx) x.ne_zero),
        sign_neg (lt_of_le_of_ne (le_of_not_gt hy) y.ne_zero)]

/-- Forgetting the sign of a field unit's value gives its unsigned valuation as a unit. -/
@[simp]
theorem toUnsigned_signedVal (x : Fˣ) :
    toUnsigned O hO (signedVal O hO x) = Units.map O.valuation.toMonoidHom x := rfl

/-- Every unsigned value has a signed lift. -/
theorem toUnsigned_surjective : Function.Surjective (toUnsigned O hO) := by
  have h : Function.Surjective (signedToUnsignedValue O) := fun γ => ⟨(1, γ), rfl⟩
  exact h.comp (signedValueQuotientEquiv O hO).surjective

/-- The signed value of minus one has unsigned value one. -/
@[simp]
theorem toUnsigned_signedVal_neg_one : toUnsigned O hO (signedVal O hO (-1)) = 1 := by
  apply Units.ext
  change O.valuation (-1 : F) = 1
  rw [Valuation.map_neg, map_one]

/-- The signed value of minus one differs from the identity. -/
theorem signedVal_neg_one_ne_one : signedVal O hO (-1) ≠ 1 := by
  intro h
  have hs := ((signedVal_eq_iff O hO (-1) 1).mp (h.trans (map_one _).symm)).2
  have hp : (0 : F) < -1 := hs.mpr zero_lt_one
  exact (not_lt_of_ge zero_le_one) (neg_pos.mp hp)

/-- The signed value of minus one squares to the identity. -/
@[simp]
theorem signedVal_neg_one_mul_self : signedVal O hO (-1) * signedVal O hO (-1) = 1 := by
  rw [← map_mul, neg_mul_neg, one_mul, map_one]

/-- The kernel of forgetting the sign consists of the identity and the value of minus one. -/
theorem toUnsigned_ker_eq_pair :
    ((toUnsigned O hO).ker : Set (Gamma O hO)) = {1, signedVal O hO (-1)} := by
  ext g
  obtain ⟨x, rfl⟩ := signedVal_surjective O hO g
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hv : O.valuation (x : F) = 1 := congrArg Units.val h
    by_cases hx : 0 < (x : F)
    · left
      rw [← map_one (signedVal O hO), signedVal_eq_iff]
      exact ⟨hv.trans (map_one O.valuation).symm, by simpa using hx⟩
    · right
      rw [signedVal_eq_iff]
      exact ⟨hv.trans (by simp), iff_of_false hx (by simp)⟩
  · rintro (h | h)
    · rw [h, map_one]
    · rw [h, toUnsigned_signedVal_neg_one]

/-- The positive signed values are the image of the positive field units. -/
def gammaPos : Subgroup (Gamma O hO) := (Units.posSubgroup F).map (signedVal O hO)

/-- A signed value is positive exactly when it has a positive representative. -/
theorem mem_gammaPos_iff (g : Gamma O hO) :
    g ∈ gammaPos O hO ↔ ∃ x : Fˣ, 0 < (x : F) ∧ signedVal O hO x = g := Iff.rfl

private theorem signedVal_mem_gammaPos_iff (x : Fˣ) :
    signedVal O hO x ∈ gammaPos O hO ↔ 0 < (x : F) := by
  rw [mem_gammaPos_iff]
  exact ⟨fun ⟨y, hy, h⟩ => ((signedVal_eq_iff O hO y x).mp h).2.mp hy,
    fun hx => ⟨x, hx, rfl⟩⟩

private theorem signedVal_neg_one_mul (x : Fˣ) :
    signedVal O hO (-1) * signedVal O hO x = signedVal O hO (-x) := by
  rw [← map_mul, neg_one_mul]

/-- Multiplication by the value of minus one exchanges positive and negative signed values. -/
theorem neg_mul_mem_gammaPos_iff (g : Gamma O hO) :
    signedVal O hO (-1) * g ∈ gammaPos O hO ↔ g ∉ gammaPos O hO := by
  obtain ⟨x, rfl⟩ := signedVal_surjective O hO g
  rw [signedVal_neg_one_mul, signedVal_mem_gammaPos_iff, signedVal_mem_gammaPos_iff,
    Units.val_neg, neg_pos]
  exact ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (le_of_not_gt h) x.ne_zero⟩

/-- Every signed value belongs to exactly one of the positive subgroup and its negative coset. -/
theorem gammaPos_or_neg (g : Gamma O hO) :
    (g ∈ gammaPos O hO ∨ signedVal O hO (-1) * g ∈ gammaPos O hO) ∧
      ¬ (g ∈ gammaPos O hO ∧ signedVal O hO (-1) * g ∈ gammaPos O hO) := by
  rw [neg_mul_mem_gammaPos_iff]
  exact ⟨Classical.em _, fun ⟨hp, hn⟩ => hn hp⟩

/-- Forgetting the sign gives a bijection from the positive signed values to the unsigned values. -/
theorem toUnsigned_gammaPos_bijective :
    Function.Bijective (fun g : gammaPos O hO => toUnsigned O hO g) := by
  constructor
  · intro g k h
    obtain ⟨x, hx, hxg⟩ := (mem_gammaPos_iff O hO g).mp g.property
    obtain ⟨y, hy, hyk⟩ := (mem_gammaPos_iff O hO k).mp k.property
    change toUnsigned O hO g = toUnsigned O hO k at h
    rw [← hxg, ← hyk, toUnsigned_signedVal, toUnsigned_signedVal] at h
    apply Subtype.ext
    rw [← hxg, ← hyk, signedVal_eq_iff]
    exact ⟨congrArg Units.val h, iff_of_true hx hy⟩
  · intro γ
    obtain ⟨g, hg⟩ := toUnsigned_surjective O hO γ
    rcases (gammaPos_or_neg O hO g).1 with hp | hn
    · exact ⟨⟨g, hp⟩, hg⟩
    · refine ⟨⟨signedVal O hO (-1) * g, hn⟩, ?_⟩
      change toUnsigned O hO (signedVal O hO (-1) * g) = γ
      rw [map_mul, toUnsigned_signedVal_neg_one, one_mul, hg]

/-- The fibre of an unsigned value consists of two signed values. -/
theorem toUnsigned_fibre_ncard (γ : O.ValueGroupˣ) :
    Set.ncard {g : Gamma O hO | toUnsigned O hO g = γ} = 2 := by
  obtain ⟨a, ha⟩ := toUnsigned_surjective O hO γ
  have hfibre : {g : Gamma O hO | toUnsigned O hO g = γ} = {a, signedVal O hO (-1) * a} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hg
      have h : g / a ∈ ((toUnsigned O hO).ker : Set (Gamma O hO)) := by
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_div, hg, ha, div_self']
      simpa only [toUnsigned_ker_eq_pair, Set.mem_insert_iff, Set.mem_singleton_iff,
        div_eq_iff_eq_mul, one_mul] using h
    · rintro (rfl | rfl)
      · exact ha
      · rw [map_mul, toUnsigned_signedVal_neg_one, one_mul, ha]
  rw [hfibre, Set.ncard_pair]
  intro h
  exact signedVal_neg_one_ne_one O hO (mul_right_cancel (h.symm.trans (one_mul a).symm))

section Counting

open scoped BigOperators

variable {l : ℕ}

/-- A sign pattern flips the indicated coordinates of a signed value tuple. -/
def signTranslate (ε : Fin l → Bool) : (Fin l → Gamma O hO) ≃ (Fin l → Gamma O hO) := by
  let translate (g : Fin l → Gamma O hO) (i : Fin l) :=
    if ε i = true then signedVal O hO (-1) * g i else g i
  have hinv : Function.Involutive translate := by
    intro g
    funext i
    by_cases hi : ε i = true <;> simp [translate, hi, ← mul_assoc]
  exact ⟨translate, translate, hinv, hinv⟩

/-- The positive lift consists of positive tuples whose unsigned tuple belongs to the given set. -/
def lift (I : Set (Fin l → O.ValueGroupˣ)) : Set (Fin l → Gamma O hO) :=
  {g | (∀ i, g i ∈ gammaPos O hO) ∧ (fun i => toUnsigned O hO (g i)) ∈ I}

/-- The inverse image of a set of unsigned tuples under the double cover, taken in each coordinate:
all signed tuples whose unsigned tuple belongs to the given set. The map on `l`-tuples is `2 ^ l` to one. -/
def doubleCover (I : Set (Fin l → O.ValueGroupˣ)) : Set (Fin l → Gamma O hO) :=
  {g | (fun i => toUnsigned O hO (g i)) ∈ I}

private theorem toUnsigned_signTranslate (ε : Fin l → Bool) (g : Fin l → Gamma O hO) :
    (fun i => toUnsigned O hO (signTranslate O hO ε g i)) =
      fun i => toUnsigned O hO (g i) := by
  funext i
  change toUnsigned O hO (if ε i = true then signedVal O hO (-1) * g i else g i) = _
  split
  · rw [map_mul, toUnsigned_signedVal_neg_one, one_mul]
  · rfl

/-- The coordinatewise inverse image is the union of the sign translates of the positive lift. -/
theorem doubleCover_eq_iUnion (I : Set (Fin l → O.ValueGroupˣ)) :
    doubleCover O hO I = ⋃ ε, signTranslate O hO ε '' lift O hO I := by
  classical
  ext g
  constructor
  · intro hg
    let ε (i : Fin l) := if g i ∈ gammaPos O hO then false else true
    refine Set.mem_iUnion.mpr ⟨ε, signTranslate O hO ε g, ⟨?_, ?_⟩, ?_⟩
    · intro i
      by_cases hi : g i ∈ gammaPos O hO <;> simp [signTranslate, ε, hi, neg_mul_mem_gammaPos_iff]
    · rw [toUnsigned_signTranslate]
      exact hg
    · exact (signTranslate O hO ε).left_inv g
  · intro hg
    obtain ⟨ε, x, hx, rfl⟩ := Set.mem_iUnion.mp hg
    change (fun i => toUnsigned O hO (signTranslate O hO ε x i)) ∈ I
    rw [toUnsigned_signTranslate]
    exact hx.2

private theorem signTranslate_mem_gammaPos_iff (ε : Fin l → Bool) (g : Fin l → Gamma O hO)
    (i : Fin l) (hg : g i ∈ gammaPos O hO) :
    signTranslate O hO ε g i ∈ gammaPos O hO ↔ ε i = false := by
  cases hi : ε i <;> simp [signTranslate, hi, hg, neg_mul_mem_gammaPos_iff]

/-- Distinct sign patterns give disjoint translates of the positive lift. -/
theorem pairwise_disjoint_signTranslate_lift (I : Set (Fin l → O.ValueGroupˣ)) :
    Pairwise (Function.onFun Disjoint (fun ε => signTranslate O hO ε '' lift O hO I)) := by
  intro ε δ hne
  apply Set.disjoint_left.mpr
  rintro g ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  apply hne
  funext i
  have hi : ε i = false ↔ δ i = false := by
    rw [← signTranslate_mem_gammaPos_iff O hO ε x i (hx.1 i),
      ← signTranslate_mem_gammaPos_iff O hO δ y i (hy.1 i), he]
  cases hε : ε i <;> cases hδ : δ i <;> simp_all

/-- Coordinatewise unsigned valuation is a bijection from the positive lift onto the base set. -/
theorem toUnsigned_lift_bijOn (I : Set (Fin l → O.ValueGroupˣ)) :
    Set.BijOn (fun (g : Fin l → Gamma O hO) i => toUnsigned O hO (g i)) (lift O hO I) I := by
  refine ⟨fun _ hg => hg.2, ?_, ?_⟩
  · intro g hg k hk h
    funext i
    have hi := (toUnsigned_gammaPos_bijective O hO).1
      (a₁ := ⟨g i, hg.1 i⟩) (a₂ := ⟨k i, hk.1 i⟩) (congrFun h i)
    exact congrArg Subtype.val hi
  · intro γ hγ
    choose g hg using fun i => (toUnsigned_gammaPos_bijective O hO).2 (γ i)
    have he : (fun i => toUnsigned O hO (g i)) = γ := funext hg
    exact ⟨fun i => g i, ⟨fun i => (g i).property, he.symm ▸ hγ⟩, he⟩

/-- An additive, sign-invariant function assigns the coordinatewise inverse image `2 ^ l` times the value of
the positive lift. -/
theorem chi_doubleCover (I : Set (Fin l → O.ValueGroupˣ))
    (𝒟 : Set (Set (Fin l → Gamma O hO))) (χ : Set (Fin l → Gamma O hO) → ℤ)
    (hEmpty : ∅ ∈ 𝒟) (hUnion : ∀ ⦃A B⦄, A ∈ 𝒟 → B ∈ 𝒟 → A ∪ B ∈ 𝒟)
    (hZero : χ ∅ = 0)
    (hAdd : ∀ ⦃A B⦄, A ∈ 𝒟 → B ∈ 𝒟 → Disjoint A B → χ (A ∪ B) = χ A + χ B)
    (hInvariant : ∀ ε ⦃A⦄, A ∈ 𝒟 → χ (signTranslate O hO ε '' A) = χ A)
    (hMem : ∀ ε, signTranslate O hO ε '' lift O hO I ∈ 𝒟) :
    χ (doubleCover O hO I) = 2 ^ l * χ (lift O hO I) := by
  classical
  let piece (ε : Fin l → Bool) := signTranslate O hO ε '' lift O hO I
  have hLift : lift O hO I ∈ 𝒟 := by
    have hId : (signTranslate O hO (fun _ : Fin l => false) :
        (Fin l → Gamma O hO) → (Fin l → Gamma O hO)) = id := by
      funext g i
      simp [signTranslate]
    simpa only [hId, Set.image_id] using hMem (fun _ => false)
  have hDisj : Pairwise (Function.onFun Disjoint piece) :=
    pairwise_disjoint_signTranslate_lift O hO I
  have hSum (s : Finset (Fin l → Bool)) :
      (⋃ ε ∈ s, piece ε) ∈ 𝒟 ∧ χ (⋃ ε ∈ s, piece ε) = ∑ ε ∈ s, χ (piece ε) := by
    induction s using Finset.induction_on with
    | empty => simpa using And.intro hEmpty hZero
    | insert ε s hε ih =>
      have hd : Disjoint (piece ε) (⋃ δ ∈ s, piece δ) :=
        Set.disjoint_iUnion_right.mpr fun δ => Set.disjoint_iUnion_right.mpr fun hδ =>
          hDisj (fun he => hε (he ▸ hδ))
      rw [Finset.set_biUnion_insert, Finset.sum_insert hε]
      exact ⟨hUnion (hMem ε) ih.1, (hAdd (hMem ε) ih.1 hd).trans (congrArg (χ (piece ε) + ·) ih.2)⟩
  have hValue (ε : Fin l → Bool) : χ (piece ε) = χ (lift O hO I) := hInvariant ε hLift
  rw [doubleCover_eq_iUnion]
  simpa [piece, hValue, Fintype.card_fun, nsmul_eq_mul] using (hSum Finset.univ).2

end Counting

section RealPuiseux

open OrderedPuiseux

/-- The positive residue subgroup specializes to the one for real Puiseux series. -/
theorem positiveResidueSubgroup_realPuiseux :
    positiveResidueSubgroup realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex =
      realPuiseuxPositiveResidueSubgroup := rfl

/-- The leading-term quotient map specializes to the one for real Puiseux series. -/
theorem vrv_realPuiseux :
    vrv realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex = realPuiseuxVrv := rfl

/-- The signed valuation specializes to the one for real Puiseux series. -/
theorem signedVal_realPuiseux :
    signedVal realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex =
      realPuiseuxSignedVal := rfl

/-- The map forgetting the sign specializes to the one for real Puiseux series. -/
theorem toUnsigned_realPuiseux :
    toUnsigned realPuiseuxValuationRing realPuiseuxValuationRing_isOrderConvex =
      realPuiseuxGammaToUnsigned := rfl

end RealPuiseux

end MotivicMilnor.Section4.SignedValueGroup
