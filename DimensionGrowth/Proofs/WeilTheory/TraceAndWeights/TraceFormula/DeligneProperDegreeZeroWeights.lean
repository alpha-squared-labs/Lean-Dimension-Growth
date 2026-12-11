/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFiniteDirectImageWeights
/-! Degree-zero weights in a proper family over any base. A geometric lift
through a fibre of finite type descends to a finite extension of the chosen
finite residue field. Equivariance of the germ identifies the relevant power
of Frobenius upstairs. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleBaseChange DimensionGrowth.AffineEtaleStalk
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Action
variable {X Y : Scheme.{0}} {K Ω : Type} [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω]
  (c : Spec (.of K) ⟶ Y)
local notation "s₀" => Spec.algebraMap K Ω
abbrev rationalGeometricPoint := Scheme.pointSmallEtale (s₀ ≫ c)
local notation "P" => rationalGeometricPoint (Ω := Ω) c
omit [IsSepClosed Ω] in
theorem fieldAutomorphism_over (g : Gal(Ω/K)) : Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ s₀ = s₀ := by
  rw [← Spec.map_comp]
  apply congrArg (fun a : K →+* Ω ↦ Spec.map (CommRingCat.ofHom a))
  ext t
  exact g.commutes t

/-- Precomposition on pointed étale neighbourhoods for any endomorphism of
the coefficient field spectrum that fixes the geometric point. -/
def fixedPointEnd {Z : Scheme.{0}} (p : Spec (.of Ω) ⟶ Z)
    (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (w : a ≫ p = p) : Scheme.pointSmallEtale p ⟶ Scheme.pointSmallEtale p :=
  ⟨Functor.whiskerLeft (Scheme.Etale.forget _) (coyoneda.map (Over.homMk a w : Over.mk p ⟶ Over.mk p).op)⟩

def rationalPointAutomorphism (g : Gal(Ω/K)) : (P) ⟶ (P) := by
  let a := Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)
  have w : a ≫ s₀ ≫ c = s₀ ≫ c := by rw [← Category.assoc,fieldAutomorphism_over]
  exact fixedPointEnd (s₀ ≫ c) a w

variable {E : Type} [Field E]
def rationalStalkAction (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} E)) :
    Gal(Ω/K) →* Module.End E (((P).sheafFiber (A := ModuleCat E)).obj F) where
  toFun g := ((rationalPointAutomorphism c g).sheafFiber.app F).hom
  map_one' := by
    have w : rationalPointAutomorphism c (1 : Gal(Ω/K)) = 𝟙 (P) := by
      apply GrothendieckTopology.Point.hom_ext
      ext V v
      apply Over.OverMorphism.ext
      change Spec.map (𝟙 (CommRingCat.of Ω)) ≫ v.left = v.left
      rw [Spec.map_id, Category.id_comp]
    rw [w]; simp; rfl
  map_mul' g h := by
    have w : rationalPointAutomorphism c (g*h) = rationalPointAutomorphism c g ≫ rationalPointAutomorphism c h := by
      apply GrothendieckTopology.Point.hom_ext
      ext V v
      apply Over.OverMorphism.ext
      let G := CommRingCat.ofHom g.toRingEquiv.toRingHom
      let H := CommRingCat.ofHom h.toRingEquiv.toRingHom
      change Spec.map (H ≫ G) ≫ v.left = Spec.map G ≫ Spec.map H ≫ v.left
      rw [Spec.map_comp, Category.assoc]
    rw [w]; simp; rfl

variable {L : Type} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
  (f : X ⟶ Y) (b : Spec (.of L) ⟶ X) (overBase : b ≫ f = Spec.algebraMap K L ≫ c)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} E))
local notation "x₀" => Spec.algebraMap L Ω ≫ b
local notation "y₀" => s₀ ≫ c
include overBase in
omit [IsSepClosed Ω] in
theorem rationalPointOver : x₀ ≫ f = y₀ := by
  rw [Category.assoc,overBase,← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun m : K →+* Ω ↦ Spec.map (CommRingCat.ofHom m) ≫ c) (IsScalarTower.algebraMap_eq K L Ω).symm

def rationalDirectImageGerm := directImageGerm f x₀ y₀ (rationalPointOver (Ω := Ω) c f b overBase) F

theorem rationalDirectImageGerm_equivariant (g : Gal(Ω/L)) :
    (rationalPointAutomorphism c (g.restrictScalars K)).sheafFiber.app ((push f E).obj F) ≫
      rationalDirectImageGerm (Ω := Ω) c f b overBase F =
      rationalDirectImageGerm (Ω := Ω) c f b overBase F ≫ (rationalPointAutomorphism b g).sheafFiber.app F := by
  apply directImageGerm_equivariant
  intro V z
  let h := Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)
  have fix : h ≫ x₀ = x₀ := by rw [← Category.assoc,fieldAutomorphism_over]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change pullback.lift (h ≫ z.left) (x₀) _ ≫ _ = (h ≫ pullback.lift z.left (x₀) _) ≫ _
    rw [pullback.lift_fst,Category.assoc,pullback.lift_fst]
  · change pullback.lift (h ≫ z.left) (x₀) _ ≫ _ = (h ≫ pullback.lift z.left (x₀) _) ≫ _
    rw [pullback.lift_snd,Category.assoc,pullback.lift_snd,fix]
end Action
section Descent
variable (K : Type) [Field K] {X Y : Scheme.{0}}
local notation "Ω" => SeparableClosure K
local notation "s₀" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))

theorem fieldPoint_finiteType_descent (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (x : Spec (.of Ω) ⟶ X) (hx : x ≫ f = s₀) :
    ∃ (L : FiniteGaloisIntermediateField K Ω) (b : Spec (.of L) ⟶ X),
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ b = x ∧ b ≫ f = Spec.algebraMap K L := by
  obtain ⟨B,j,_,hj,_⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := x default) (U := ⊤) (by simp)
  have sub : Set.range x ⊆ Set.range j := by rintro _ ⟨z,rfl⟩; rwa [Subsingleton.elim z default]
  let t := IsOpenImmersion.lift j x sub
  have fac : t ≫ j = x := IsOpenImmersion.lift_fac _ _ _
  let a := (Spec.preimage (j ≫ f)).hom
  let : Algebra K B := a.toAlgebra
  have hf : Spec.algebraMap K B = j ≫ f := Spec.map_preimage _
  have : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap K B))).mp
      (by change LocallyOfFiniteType (Spec.algebraMap K B); rw [hf]; infer_instance))
  have ht : t ≫ Spec.algebraMap K B = s₀ := by rw [hf,← Category.assoc,fac,hx]
  obtain ⟨L,b,hb⟩ := finiteAlgebraPoint_factors K B t ht
  let k := Spec.map (CommRingCat.ofHom b.toRingHom)
  refine ⟨L,k ≫ j,?_,?_⟩
  · rw [← Category.assoc, ← Spec.map_comp]
    exact (congrArg (· ≫ j) hb).trans fac
  · rw [Category.assoc, ← hf,← Spec.map_comp]
    exact congrArg (fun m : K →+* L ↦ Spec.map (CommRingCat.ofHom m)) b.comp_algebraMap

theorem fibrePoint_finiteType_descent (f : X ⟶ Y) [LocallyOfFiniteType f] (c : Spec (.of K) ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (hx : x ≫ f = s₀ ≫ c) :
    ∃ (L : FiniteGaloisIntermediateField K Ω) (b : Spec (.of L) ⟶ X),
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ b = x ∧ b ≫ f = Spec.algebraMap K L ≫ c := by
  let p := pullback.fst c f
  let r := pullback.lift (s₀) x hx.symm
  obtain ⟨L,b,hb,hf⟩ := fieldPoint_finiteType_descent K p r (pullback.lift_fst ..)
  refine ⟨L,b ≫ pullback.snd c f,?_,?_⟩
  · rw [← Category.assoc,hb]
    exact pullback.lift_snd ..
  · rw [Category.assoc,← pullback.condition,← Category.assoc,hf]

end Descent
section Weights
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [proper : IsProper f]
  {K E : Type} [Field K] [Fintype K] [Field E] (c : Spec (.of K) ⟶ Y)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} E))
local notation "Ω₁" => SeparableClosure K
local notation "G₁" => (push f E).obj F
local notation "T₁" => rationalStalkAction c (G₁) (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω₁)⁻¹
local instance (L : FiniteGaloisIntermediateField K Ω₁) : Fintype L :=
  @Fintype.ofFinite L (Module.finite_of_finite K)
include proper in
/-- A Frobenius eigenvalue of R⁰f_* is detected in a closed point stalk of
the geometric fibre, after raising it to the residue field degree. -/
theorem properDirectImage_eigenvalue_lifts {μ : E} (eig : (T₁).HasEigenvalue μ) :
    ∃ (L : FiniteGaloisIntermediateField K Ω₁) (b : Spec (.of L) ⟶ X),
      b ≫ f = Spec.algebraMap K L ≫ c ∧
      (rationalStalkAction b F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹).HasEigenvalue
        (μ ^ Module.finrank K L) := by
  classical
  let : PerfectField Ω₁ := Algebra.IsAlgebraic.perfectField K
  have : IsAlgClosed Ω₁ := inferInstance
  let y := Spec.algebraMap K Ω₁ ≫ c
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  obtain ⟨x,hx,nz⟩ : ∃ (x : Spec (.of Ω₁) ⟶ X) (hx : x ≫ f = y),
      directImageGerm f x y hx F v ≠ 0 := by
    by_contra! zero
    exact hv.2 (properDirectImageGerm_detects f y F v zero)
  obtain ⟨L,b,rfl,proj⟩ := fibrePoint_finiteType_descent K f c x hx
  refine ⟨L,b,proj,?_⟩
  let g := (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹
  let m := rationalDirectImageGerm (Ω := Ω₁) c f b proj F
  have action : m (rationalStalkAction c (G₁) (g.restrictScalars K) v) =
      rationalStalkAction b F g (m v) := ConcreteCategory.congr_hom (rationalDirectImageGerm_equivariant c f b proj F g) v
  have power : rationalStalkAction c (G₁) (g.restrictScalars K) = (T₁) ^ Module.finrank K L := by
    change rationalStalkAction c (G₁) ((AlgEquiv.restrictScalarsHom K) g) = _
    rw [show (AlgEquiv.restrictScalarsHom K) g = _ from geometricFrobenius_restrict L,map_pow]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := m v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,nz⟩
  rw [← action,power,hv.pow_apply,map_smul]

variable [CharZero E]
include proper in
theorem properDirectImage_weights (W : Set ℤ)
    (h : ∀ (L : FiniteGaloisIntermediateField K Ω₁) (b : Spec (.of L) ⟶ X),
       b ≫ f = Spec.algebraMap K L ≫ c → ∀ ν : E,
       (rationalStalkAction b F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹).HasEigenvalue ν →
       ∃ w ∈ W, IsIntegral ℚ ν ∧ ∀ z ∈ (minpoly ℚ ν).aroots ℂ, ‖z‖ = (Fintype.card L : ℝ) ^ ((w : ℝ) / 2))
    {μ : E} (eig : (T₁).HasEigenvalue μ) : ∃ w ∈ W, IsIntegral ℚ μ ∧
      ∀ z ∈ (minpoly ℚ μ).aroots ℂ, ‖z‖ = (Fintype.card K : ℝ) ^ ((w : ℝ) / 2) := by
  obtain ⟨L,b,proj,up⟩ := properDirectImage_eigenvalue_lifts f c F eig
  obtain ⟨w,hw,alg,weights⟩ := h L b proj _ up
  rw [Module.card_eq_pow_finrank (K := K) (V := L), Nat.cast_pow] at weights
  exact ⟨w,hw,weilWeight_of_pow (Nat.cast_nonneg _) (Module.finrank_pos (R := K) (M := L)) alg weights⟩
end Weights

end DimensionGrowth.Deligne
