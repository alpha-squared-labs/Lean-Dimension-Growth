/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneProperDegreeZeroWeights
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactPointAction

/-! Frobenius weights for the zeroth compactly supported direct image.
For any compactification, a nonzero eigenvector is detected at a finite-field
point of the open fibre. The boundary contributes zero by extension by zero. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange DimensionGrowth.AffineEtaleStalk
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
  {E Ω : Type} [Field E] [Field Ω] [IsSepClosed Ω] (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} E))
local notation "J" => (extensionByZero j E).obj F

private theorem extensionByZero_interiorEigenvalue
    (p : Spec (.of Ω) ⟶ U) (t : Spec (.of Ω) ⟶ X) (e : p ≫ j = t)
    (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (hp : a ≫ p = p) (ht : a ≫ t = t)
    {μ : E} (eig : Module.End.HasEigenvalue ((fixedPointEnd t a ht).sheafFiber.app (J)).hom μ) :
    Module.End.HasEigenvalue ((fixedPointEnd p a hp).sheafFiber.app F).hom μ := by
  subst t
  let u := fixedPointEnd p a hp
  let v := fixedPointEnd (p ≫ j) a ht
  let i := (extensionByZero_interiorStalk (R := E) j p).app F
  have comm : i.inv ≫ v.sheafFiber.app (J) = u.sheafFiber.app F ≫ i.inv :=
    extensionByZero_interiorStalk_pointMap j p u v (fun _ _ ↦ Over.OverMorphism.ext rfl) F
  obtain ⟨x,hx⟩ := eig.exists_hasEigenvector
  let y := i.hom x
  have eq : i.inv y = x := ConcreteCategory.congr_hom i.hom_inv_id x
  have ny : y ≠ 0 := fun zero ↦ hx.2 (eq.symm.trans (zero ▸ map_zero i.inv.hom))
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := y)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,ny⟩
  apply (ModuleCat.mono_iff_injective i.inv).mp inferInstance
  change i.inv (u.sheafFiber.app F y) = _
  have move : v.sheafFiber.app (J) (i.inv y) = i.inv (u.sheafFiber.app F y) := ConcreteCategory.congr_hom comm y
  rw [← move, map_smul,eq]
  exact Module.End.mem_eigenspace_iff.mp hx.1

variable {L : Type} [Field L] [Algebra L Ω]
theorem extensionByZero_rationalEigenvalue (b : Spec (.of L) ⟶ X) (g : Gal(Ω/L)) {μ : E}
    (eig : (rationalStalkAction b (J) g).HasEigenvalue μ) :
    ∃ c : Spec (.of L) ⟶ U, c ≫ j = b ∧ (rationalStalkAction c F g).HasEigenvalue μ := by
  let t := Spec.algebraMap L Ω ≫ b
  have mem : t default ∈ Set.range j := by
    by_contra no
    have z := extensionByZero_geometricBoundary j F t no
    obtain ⟨x,hx⟩ := eig.exists_hasEigenvector
    have : Subsingleton (((Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat E)).obj (J)) :=
      ModuleCat.isZero_iff_subsingleton.mp z
    exact hx.2 (Subsingleton.elim _ _)
  have inside : b default ∈ Set.range j := by
    change b (Spec.algebraMap L Ω default) ∈ _ at mem
    rwa [Subsingleton.elim (Spec.algebraMap L Ω default) default] at mem
  let c := liftPointToOpen j b inside
  have fac : c ≫ j = b := liftPointToOpen_fac .. 
  let h := Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom)
  have fixed (Z : Scheme.{0}) (v : Spec (.of L) ⟶ Z) : h ≫ Spec.algebraMap L Ω ≫ v = Spec.algebraMap L Ω ≫ v := by
    rw [← Category.assoc,fieldAutomorphism_over]
  refine ⟨c,fac,?_⟩
  apply extensionByZero_interiorEigenvalue j F (Spec.algebraMap L Ω ≫ c) t
    ((Category.assoc _ _ _).trans (congrArg (Spec.algebraMap L Ω ≫ ·) fac)) h (fixed U c) (fixed X b)
  exact eig

variable (f : X ⟶ Y) [proper : IsProper f] {K : Type} [Field K] [Fintype K] (c : Spec (.of K) ⟶ Y)
local notation "Ω₁" => SeparableClosure K
local notation "T₀" => rationalStalkAction c (((push f E).rightDerived 0).obj (J)) (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω₁)⁻¹
local instance (L : FiniteGaloisIntermediateField K Ω₁) : Fintype L :=
  @Fintype.ofFinite L (Module.finite_of_finite K)

omit [Fintype K] in
theorem rationalStalkAction_eigenvalue_of_mono {H I : Sheaf Y.smallEtaleTopology (ModuleCat.{0} E)}
    (m : H ⟶ I) [Mono m] (g : Gal(Ω₁/K)) {μ : E} (eig : (rationalStalkAction c H g).HasEigenvalue μ) :
    (rationalStalkAction c I g).HasEigenvalue μ := by
  let P := rationalGeometricPoint (Ω := Ω₁) c
  let v := rationalPointAutomorphism c g
  let n := P.sheafFiber.map m
  have inj := (ModuleCat.mono_iff_injective n).mp (inferInstanceAs (Mono (P.sheafFiber.map m)))
  obtain ⟨x,hx⟩ := eig.exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := n x)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun h ↦ hx.2 (inj (h.trans (map_zero n.hom).symm))⟩
  exact (ConcreteCategory.congr_hom (v.sheafFiber.naturality m) x).trans
    ((congrArg n (Module.End.mem_eigenspace_iff.mp hx.1)).trans (map_smul n.hom μ x))

include proper in
theorem compactDegreeZero_eigenvalue_lifts {μ : E} (eig : (T₀).HasEigenvalue μ) :
    ∃ (L : FiniteGaloisIntermediateField K Ω₁) (b : Spec (.of L) ⟶ U),
      b ≫ (j ≫ f) = Spec.algebraMap K L ≫ c ∧
      (rationalStalkAction b F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹).HasEigenvalue
        (μ ^ Module.finrank K L) := by
  let e := ((push f E).rightDerivedZeroIsoSelf.app (J))
  have ordinary := rationalStalkAction_eigenvalue_of_mono c e.hom _ eig
  obtain ⟨L,t,ht,up⟩ := properDirectImage_eigenvalue_lifts f c (J) ordinary
  obtain ⟨b,hb,up'⟩ := extensionByZero_rationalEigenvalue j F t _ up
  exact ⟨L,b,by rw [← Category.assoc,hb,ht],up'⟩

variable [CharZero E]
include proper in
theorem compactDegreeZero_weights (W : Set ℤ)
    (h : ∀ (L : FiniteGaloisIntermediateField K Ω₁) (b : Spec (.of L) ⟶ U),
       b ≫ (j ≫ f) = Spec.algebraMap K L ≫ c → ∀ ν : E,
       (rationalStalkAction b F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₁)⁻¹).HasEigenvalue ν →
       ∃ w ∈ W, IsIntegral ℚ ν ∧ ∀ z ∈ (minpoly ℚ ν).aroots ℂ, ‖z‖ = (Fintype.card L : ℝ) ^ ((w : ℝ) / 2))
    {μ : E} (eig : (T₀).HasEigenvalue μ) : ∃ w ∈ W, IsIntegral ℚ μ ∧
      ∀ z ∈ (minpoly ℚ μ).aroots ℂ, ‖z‖ = (Fintype.card K : ℝ) ^ ((w : ℝ) / 2) := by
  let e := ((push f E).rightDerivedZeroIsoSelf.app (J))
  apply properDirectImage_weights f c (J) W _ (rationalStalkAction_eigenvalue_of_mono c e.hom _ eig)
  intro L b hb ν e
  obtain ⟨v,hv,up⟩ := extensionByZero_rationalEigenvalue j F b _ e
  exact h L v (by rw [← Category.assoc,hv,hb]) ν up

end DimensionGrowth.Deligne
