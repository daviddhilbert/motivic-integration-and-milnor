import MilnorSection3.Variety.DihedralRing

/-!
# Section 3 · Remark 3.5 on varieties: the twist `𝐗 ↦ 𝐗^φ` and the involution of `K^{♭, δ̂} Var_ℝ`

Formalization of the statements of Remark 3.5 of *Motivic integration and Milnor fiber*
(G. Fichou and Y. Yin) that concern varieties and the ring `K^{♭, δ̂} Var_ℝ`.

The group-theoretic statements (`φ`, `φ² = conj ξ⁻¹`, the change of generator `ξ' = ξ ρ²`) are in
`MilnorSection3/Dihedral.lean` (`remark_3_5_aut`, `remark_3_5_aut_sq`, `remark_3_5_other_generator`).
This file proves, for every `ξ ∈ μ̂` (the constructions do not need `ξ` to be a generator):

* `DihedralVariety.twist ξ 𝐗`: the object `𝐗^φ`, with the same underlying `μ̂`-equivariant variety
  and the real structure `c ĥ(ξ)` (`twist_sigma`); its full `δ̂`-action is `ĥ ∘ φ`
  (`twist_action`), so in particular it is a good `δ̂`-action;
* functoriality on equivariant morphisms and isomorphisms (`Morphism.twist`, `Iso.twist`);
* `twistTwiceIso ξ 𝐗 : Iso 𝐗 ((𝐗^φ)^φ)`, with underlying map `ĥ(ξ⁻¹)`;
* `twistChangeIso`: for `ξ' = ξ ρ²`, an isomorphism `𝐗^{φ_ξ} ≅ 𝐗^{φ_ξ'}` with underlying map
  `ĥ(ρ⁻¹)`;
* compatibility with products (`twistProductIso`), the point and the empty object, and the scissor
  relations (`ClosedOpen.twist`);
* the ring involution `twistRaw ξ : K^{♭, δ̂} Var_ℝ ≃+* K^{♭, δ̂} Var_ℝ`, `[𝐗] ↦ [𝐗^φ]`
  (`twistRaw_cls`, `twistRaw_involutive`), its independence of the topological generator
  (`twistRaw_eq_of_isTopologicalGenerator`), and the natural involution `remark_3_5_involutionRaw`
  defined with the generator `ξ = (exp(2πi/n))_n` of the proof of Lemma 3.3.

The statement on `K^δ̂ Var_ℝ` (preservation of the elements (3.2)) needs the linear-action ideal and
is proved in `Variety/DihedralTwistIdeal.lean`.

## Namespace conventions

* Auxiliary lemmas live in `MotivicMilnor.Section3.DihedralVariety.DihedralTwist`.
* The paper-level constructions live in `MotivicMilnor.Section3.DihedralVariety`, and
  `remark_3_5_involutionRaw` in `MotivicMilnor.Section3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace
open DiamondIntegral.Section5
open MotivicMilnor.Section2

namespace MotivicMilnor.Section3

namespace DihedralVariety

namespace DihedralTwist

/-- The twisted real-structure involution `c ĥ(ξ) = σ * ĥ(ξ)` of a dihedral variety. -/
def twistSigma (ξ : muHat) (X : Object) : Aut X.rot.scheme :=
  X.sigma * X.rot.action ξ

theorem twistSigma_hom (ξ : muHat) (X : Object) :
    (twistSigma ξ X).asIso.hom = (X.rot.action ξ).asIso.hom ≫ X.real.sigma.asIso.hom :=
  rfl

theorem twistSigma_sq (ξ : muHat) (X : Object) : twistSigma ξ X * twistSigma ξ X = 1 := by
  unfold twistSigma
  calc X.sigma * X.rot.action ξ * (X.sigma * X.rot.action ξ)
      = (X.sigma * X.rot.action ξ * X.sigma) * X.rot.action ξ := by group
    _ = X.rot.action ξ⁻¹ * X.rot.action ξ := by rw [X.sigma_inversion]
    _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

/-- The twisted real structure `c ĥ(ξ)` on the underlying complex variety. -/
def twistReal (ξ : muHat) (X : Object) : RealStructure (underlyingComplex X.rot) where
  sigma := twistSigma ξ X
  overConj := by
    change ((X.rot.action ξ).asIso.hom ≫ X.real.sigma.asIso.hom) ≫ X.rot.toC =
      X.rot.toC ≫ specConj
    rw [Category.assoc]
    have h := X.real.overConj
    change X.real.sigma.asIso.hom ≫ X.rot.toC = X.rot.toC ≫ specConj at h
    rw [h, ← Category.assoc, X.rot.overC ξ]
  sq := twistSigma_sq ξ X

theorem twistSigma_inversion (ξ : muHat) (X : Object) (η : muHat) :
    twistSigma ξ X * X.rot.action η * twistSigma ξ X = X.rot.action η⁻¹ := by
  unfold twistSigma
  have hcomm : X.rot.action ξ * X.rot.action η = X.rot.action (ξ * η) := (map_mul _ _ _).symm
  calc X.sigma * X.rot.action ξ * X.rot.action η * (X.sigma * X.rot.action ξ)
      = (X.sigma * (X.rot.action ξ * X.rot.action η) * X.sigma) * X.rot.action ξ := by group
    _ = X.rot.action (ξ * η)⁻¹ * X.rot.action ξ := by rw [hcomm, X.sigma_inversion]
    _ = X.rot.action η⁻¹ := by
        rw [← map_mul]
        congr 1
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

end DihedralTwist

open DihedralTwist

/-- **Remark 3.5** (the object `𝐗^φ`).

The underlying `μ̂`-equivariant variety is unchanged (`twist_rot`), the real structure is
`c ĥ(ξ) = σ * ĥ(ξ)` (`twist_sigma`), and the full `δ̂`-action is `ĥ ∘ φ` (`twist_action`). The
construction makes sense for every `ξ ∈ μ̂`. -/
def twist (ξ : muHat) (X : Object) : Object where
  rot := X.rot
  real := twistReal ξ X
  inversion η := twistSigma_inversion ξ X η
  good x := by
    obtain ⟨U, hU, hU1, hU2⟩ := X.good x
    refine ⟨U, hU, hU1, fun η => ?_⟩
    have hσ : (twistReal ξ X).sigma.asIso.hom x =
        schemePointAction X.rot.action ξ⁻¹ (X.real.sigma.asIso.hom x) := by
      have h := X.real_mul_rot ξ
      have h' := congrArg (fun a : Aut X.rot.scheme => a.asIso.hom x) h
      exact h'
    rw [hσ, ← schemePointAction_mul]
    exact hU2 (η * ξ⁻¹)

@[simp]
theorem twist_rot (ξ : muHat) (X : Object) : (twist ξ X).rot = X.rot :=
  rfl

theorem twist_sigma (ξ : muHat) (X : Object) :
    (twist ξ X).sigma = X.sigma * X.rot.action ξ :=
  rfl

theorem twist_real_sigma_hom (ξ : muHat) (X : Object) :
    (twist ξ X).real.sigma.asIso.hom = (X.rot.action ξ).asIso.hom ≫ X.real.sigma.asIso.hom :=
  rfl

/-- **Remark 3.5**: the full `δ̂`-action of `𝐗^φ` is `ĥ ∘ φ`. -/
theorem twist_action (ξ : muHat) (X : Object) :
    (twist ξ X).action = X.action.comp (remark_3_5_aut ξ).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  change (twist ξ X).action g = X.action (remark_3_5_aut ξ g)
  rcases deltaHat_eq_inl_or_inl_mul_conj g with ⟨η, rfl⟩ | ⟨η, rfl⟩
  · rw [remark_3_5_aut_inl, Object.action_inl, Object.action_inl]
    rfl
  · rw [map_mul (twist ξ X).action, Object.action_inl (twist ξ X), Object.action_conj (twist ξ X),
      map_mul (remark_3_5_aut ξ), remark_3_5_aut_inl, remark_3_5_aut_conj, map_mul X.action,
      map_mul X.action, Object.action_inl X, Object.action_conj X, Object.action_inl X]
    rfl

/-- **Remark 3.5**: composing the action on `X` with `remark_3_5_aut ξ` satisfies the good
`δ̂`-action condition with respect to the twisted real structure `c ĥ(ξ)`. -/
theorem twist_isGoodDeltaHatAction (ξ : muHat) (X : Object) :
    IsGoodDeltaHatAction (twist ξ X).toRealForm (X.action.comp (remark_3_5_aut ξ).toMonoidHom) := by
  rw [← twist_action]
  exact (twist ξ X).isGoodDeltaHatAction

/-! ### Functoriality -/

/-- An equivariant morphism `𝐗 → 𝐘` is also an equivariant morphism `𝐗^φ → 𝐘^φ`. -/
def Morphism.twist (ξ : muHat) {X Y : Object} (f : Morphism X Y) :
    Morphism (DihedralVariety.twist ξ X) (DihedralVariety.twist ξ Y) where
  rot := f.rot
  commutes := by
    rw [twist_real_sigma_hom, twist_real_sigma_hom, Category.assoc, f.commutes,
      ← Category.assoc, f.rot.equivariant ξ, Category.assoc]

@[simp]
theorem Morphism.twist_rot (ξ : muHat) {X Y : Object} (f : Morphism X Y) :
    (f.twist ξ).rot = f.rot :=
  rfl

/-- An equivariant isomorphism `𝐗 ≅ 𝐘` is also an equivariant isomorphism `𝐗^φ ≅ 𝐘^φ`. -/
def Iso.twist (ξ : muHat) {X Y : Object} (e : Iso X Y) :
    Iso (DihedralVariety.twist ξ X) (DihedralVariety.twist ξ Y) where
  rot := e.rot
  commutes := by
    rw [twist_real_sigma_hom, twist_real_sigma_hom, Category.assoc, e.commutes,
      ← Category.assoc, e.rot.equivariant ξ, Category.assoc]

@[simp]
theorem Iso.twist_rot (ξ : muHat) {X Y : Object} (e : Iso X Y) :
    (e.twist ξ).rot = e.rot :=
  rfl

/-! ### `ĥ(ξ⁻¹) : 𝐗 ≅ (𝐗^φ)^φ` and the change of generator -/

/-- The `μ̂`-equivariant automorphism `ĥ(η)` of the underlying variety of a dihedral variety. -/
def rotIso (X : Object) (η : muHat) : EquivariantVariety.Iso X.rot X.rot where
  iso := (X.rot.action η).asIso
  overC := X.rot.overC η
  equivariant h := by
    have hc := congrArg (fun a : Aut X.rot.scheme => a.asIso.hom)
      (show X.rot.action η * X.rot.action h = X.rot.action h * X.rot.action η by
        rw [← map_mul, ← map_mul, mul_comm])
    simpa only [Aut.mul_asIso, Iso.trans_hom] using hc

theorem rotIso_hom (X : Object) (η : muHat) :
    (rotIso X η).iso.hom = (X.rot.action η).asIso.hom :=
  rfl

/-- **Remark 3.5**: `ĥ(ξ⁻¹)` gives a `δ̂`-equivariant isomorphism `X ≅ (X^φ)^φ` witnessing
involutivity of the twist up to isomorphism. -/
def twistTwiceIso (ξ : muHat) (X : Object) :
    Iso X (twist ξ (twist ξ X)) where
  rot := rotIso X ξ⁻¹
  commutes := by
    -- `ĥ(ξ⁻¹) σ = σ ĥ(ξ) = (σ ĥ(ξ) ĥ(ξ)) ĥ(ξ⁻¹)`
    have h1 : X.sigma * X.rot.action ξ = X.rot.action ξ⁻¹ * X.sigma := X.real_mul_rot ξ
    have h2 : X.rot.action ξ⁻¹ * X.sigma =
        (X.sigma * X.rot.action ξ * X.rot.action ξ) * X.rot.action ξ⁻¹ := by
      rw [← h1, mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, mul_one]
    have h3 := congrArg (fun a : Aut X.rot.scheme => a.asIso.hom) h2
    simp only [Aut.mul_asIso, Iso.trans_hom] at h3
    change X.sigma.asIso.hom ≫ (X.rot.action ξ⁻¹).asIso.hom =
      (X.rot.action ξ⁻¹).asIso.hom ≫ ((X.rot.action ξ).asIso.hom ≫
        ((X.rot.action ξ).asIso.hom ≫ X.sigma.asIso.hom))
    simpa only [Category.assoc] using h3

theorem twistTwiceIso_hom (ξ : muHat) (X : Object) :
    (twistTwiceIso ξ X).rot.iso.hom = (X.rot.action ξ⁻¹).asIso.hom :=
  rfl

/-- **Remark 3.5** (change of generator): for any `ξ ρ : μ̂`, `ĥ(ρ⁻¹)` gives a `δ̂`-equivariant
isomorphism `𝐗^{φ_ξ} ≅ 𝐗^{φ_{ξ ρ²}}`. -/
def twistChangeIso (ξ ρ : muHat) (X : Object) :
    Iso (twist ξ X) (twist (ξ * ρ ^ 2) X) where
  rot := rotIso X ρ⁻¹
  commutes := by
    -- `ĥ(ρ⁻¹) σ ĥ(ξ) = σ ĥ(ρ) ĥ(ξ) = σ ĥ(ξ ρ²) ĥ(ρ⁻¹)`
    have h1 : X.rot.action ρ⁻¹ * (X.sigma * X.rot.action ξ) =
        (X.sigma * X.rot.action (ξ * ρ ^ 2)) * X.rot.action ρ⁻¹ := by
      have hr : X.rot.action ρ⁻¹ * X.sigma = X.sigma * X.rot.action ρ := by
        have := X.real_mul_rot ρ
        exact this.symm
      calc X.rot.action ρ⁻¹ * (X.sigma * X.rot.action ξ)
          = (X.rot.action ρ⁻¹ * X.sigma) * X.rot.action ξ := by group
        _ = X.sigma * (X.rot.action ρ * X.rot.action ξ) := by rw [hr, mul_assoc]
        _ = X.sigma * X.rot.action (ξ * ρ ^ 2 * ρ⁻¹) := by
            rw [← map_mul]
            congr 2
            rw [pow_two, mul_comm ρ ξ]
            group
        _ = (X.sigma * X.rot.action (ξ * ρ ^ 2)) * X.rot.action ρ⁻¹ := by
            rw [map_mul, mul_assoc]
    have h3 := congrArg (fun a : Aut X.rot.scheme => a.asIso.hom) h1
    simp only [Aut.mul_asIso, Iso.trans_hom] at h3
    change ((X.rot.action ξ).asIso.hom ≫ X.sigma.asIso.hom) ≫
        (X.rot.action ρ⁻¹).asIso.hom =
      (X.rot.action ρ⁻¹).asIso.hom ≫
        ((X.rot.action (ξ * ρ ^ 2)).asIso.hom ≫ X.sigma.asIso.hom)
    simpa only [Category.assoc] using h3

theorem twistChangeIso_hom (ξ ρ : muHat) (X : Object) :
    (twistChangeIso ξ ρ X).rot.iso.hom = (X.rot.action ρ⁻¹).asIso.hom :=
  rfl

/-- **Remark 3.5**: for two topological generators `ξ`, `ξ'` of `μ̂`, the objects `𝐗^{φ_ξ}` and
`𝐗^{φ_ξ'}` are isomorphic (by `ĥ(ρ⁻¹)` with `ξ' = ξ ρ²`). -/
theorem twist_iso_of_isTopologicalGenerator {ξ ξ' : muHat}
    (hξ : IsTopologicalGenerator ξ) (hξ' : IsTopologicalGenerator ξ') (X : Object) :
    Nonempty (Iso (twist ξ X) (twist ξ' X)) := by
  obtain ⟨ρ, hρ, -⟩ := remark_3_5_other_generator hξ hξ'
  rw [hρ]
  exact ⟨twistChangeIso ξ ρ X⟩

/-! ### Products, point, empty object, scissors -/

/-- **Remark 3.5** (the twist respects products): the canonical product presentation of `𝐗 × 𝐘`
is also a product presentation of `(𝐗 × 𝐘)^φ` by `𝐗^φ` and `𝐘^φ`. -/
def twistProductPresentation (ξ : muHat) (X Y : Object) :
    ProductPresentation (twist ξ (product X Y)) (twist ξ X) (twist ξ Y) where
  rot := (productPresentation X Y).rot
  fst_real := by
    have h1 := (productPresentation X Y).fst_real
    have h2 := (productPresentation X Y).rot.fst.equivariant ξ
    rw [twist_real_sigma_hom, twist_real_sigma_hom, Category.assoc, h1, ← Category.assoc, h2,
      Category.assoc]
  snd_real := by
    have h1 := (productPresentation X Y).snd_real
    have h2 := (productPresentation X Y).rot.snd.equivariant ξ
    rw [twist_real_sigma_hom, twist_real_sigma_hom, Category.assoc, h1, ← Category.assoc, h2,
      Category.assoc]

/-- **Remark 3.5** (the twist respects products): `(𝐗 × 𝐘)^φ ≅ 𝐗^φ × 𝐘^φ`. -/
def twistProductIso (ξ : muHat) (X Y : Object) :
    Iso (twist ξ (product X Y)) (product (twist ξ X) (twist ξ Y)) :=
  (twistProductPresentation ξ X Y).toProductIso

/-- The twist of the point `Spec ℂ` (trivial `μ̂`-action) is isomorphic to the point. -/
def twistPointIso (ξ : muHat) : Iso (twist ξ pointObject) pointObject :=
  haveI : IsIso (twist ξ pointObject).rot.toC := by
    change IsIso (𝟙 (Spec (.of ℂ)))
    infer_instance
  isoPointOfIsIso (twist ξ pointObject)

/-- The twist of the empty object is isomorphic to the empty object. -/
def twistEmptyIso (ξ : muHat) : Iso (twist ξ emptyObject) emptyObject :=
  isoEmptyOfIsEmpty (twist ξ emptyObject) emptyObject_isEmpty

/-- **Remark 3.5** (the twist respects the scissor relations). -/
theorem ClosedOpen.twist (ξ : muHat) {X Y Z : Object} (h : ClosedOpen X Y Z) :
    ClosedOpen (DihedralVariety.twist ξ X) (DihedralVariety.twist ξ Y)
      (DihedralVariety.twist ξ Z) := by
  obtain ⟨i, j, hi, hj, hc⟩ := h
  exact ⟨i.twist ξ, j.twist ξ, hi, hj, hc⟩

/-! ### The ring involution of `K^{♭, δ̂} Var_ℝ` -/

/-- The scissor-multiplicative invariant `𝐗 ↦ [𝐗^φ]`. -/
def twistInvariant (ξ : muHat) : Invariant Raw where
  toFun X := cls (twist ξ X)
  iso e := cls_iso (e.twist ξ)
  empty := by rw [cls_iso (twistEmptyIso ξ), cls_emptyObject]
  unit := by rw [cls_iso (twistPointIso ξ), cls_pointObject]
  product X Y := cls_product (twistProductPresentation ξ X Y)
  scissor h := cls_scissor (h.twist ξ)

/-- The ring endomorphism `[𝐗] ↦ [𝐗^φ]` of `K^{♭, δ̂} Var_ℝ`. -/
def twistRawHom (ξ : muHat) : Raw →+* Raw :=
  lift (twistInvariant ξ)

@[simp]
theorem twistRawHom_cls (ξ : muHat) (X : Object) :
    twistRawHom ξ (cls X) = cls (twist ξ X) :=
  lift_cls (twistInvariant ξ) X

theorem twistRawHom_comp_self (ξ : muHat) :
    (twistRawHom ξ).comp (twistRawHom ξ) = RingHom.id Raw := by
  apply hom_ext
  intro X
  rw [RingHom.comp_apply, twistRawHom_cls, twistRawHom_cls, RingHom.id_apply]
  exact (cls_iso (twistTwiceIso ξ X)).symm

/-- **Remark 3.5**.

The ring involution `twistRaw ξ` of `K^{♭, δ̂} Var_ℝ` with `twistRaw ξ [𝐗] = [𝐗^φ]`; it is its own
inverse (`twistRaw_symm`, `twistRaw_involutive`). -/
def twistRaw (ξ : muHat) : Raw ≃+* Raw :=
  RingEquiv.ofRingHom (twistRawHom ξ) (twistRawHom ξ) (twistRawHom_comp_self ξ)
    (twistRawHom_comp_self ξ)

@[simp]
theorem twistRaw_cls (ξ : muHat) (X : Object) : twistRaw ξ (cls X) = cls (twist ξ X) :=
  twistRawHom_cls ξ X

theorem twistRaw_apply (ξ : muHat) (x : Raw) : twistRaw ξ x = twistRawHom ξ x :=
  rfl

/-- **Remark 3.5**: `[𝐗] ↦ [𝐗^φ]` is an involution. -/
theorem twistRaw_involutive (ξ : muHat) : Function.Involutive (twistRaw ξ) := fun x => by
  change ((twistRawHom ξ).comp (twistRawHom ξ)) x = x
  rw [twistRawHom_comp_self, RingHom.id_apply]

theorem twistRaw_symm (ξ : muHat) : (twistRaw ξ).symm = twistRaw ξ :=
  RingEquiv.ext fun x => by
    apply (twistRaw ξ).injective
    rw [RingEquiv.apply_symm_apply, twistRaw_involutive]

/-- **Remark 3.5**: the involution `[𝐗] ↦ [𝐗^φ]` does not depend on the topological generator `ξ`. -/
theorem twistRaw_eq_of_isTopologicalGenerator {ξ ξ' : muHat}
    (hξ : IsTopologicalGenerator ξ) (hξ' : IsTopologicalGenerator ξ') :
    twistRaw ξ = twistRaw ξ' := by
  have h : twistRawHom ξ = twistRawHom ξ' := by
    apply hom_ext
    intro X
    rw [twistRawHom_cls, twistRawHom_cls]
    obtain ⟨e⟩ := twist_iso_of_isTopologicalGenerator hξ hξ' X
    exact cls_iso e
  exact RingEquiv.ext fun x => congrArg (fun f : Raw →+* Raw => f x) h

end DihedralVariety

/-- **Remark 3.5** (the natural ring involution of `K^{♭, δ̂} Var_ℝ`), defined with the topological
generator `ξ = (exp(2πi/n))_{n ≥ 1}` of the proof of Lemma 3.3 (`windingRootSystem`); by
`remark_3_5_involutionRaw_eq` it equals `twistRaw ξ` for every topological generator `ξ`. -/
def remark_3_5_involutionRaw : KFlatDeltaHatVarR ≃+* KFlatDeltaHatVarR :=
  DihedralVariety.twistRaw windingRootSystem

/-- **Remark 3.5**: `remark_3_5_involutionRaw [𝐗] = [𝐗^φ]` for `φ` built from any topological
generator of `μ̂`. -/
theorem remark_3_5_involutionRaw_eq {ξ : muHat} (hξ : IsTopologicalGenerator ξ) :
    remark_3_5_involutionRaw = DihedralVariety.twistRaw ξ :=
  DihedralVariety.twistRaw_eq_of_isTopologicalGenerator isTopologicalGenerator_windingRootSystem hξ

theorem remark_3_5_involutionRaw_involutive : Function.Involutive remark_3_5_involutionRaw :=
  DihedralVariety.twistRaw_involutive windingRootSystem

end MotivicMilnor.Section3
