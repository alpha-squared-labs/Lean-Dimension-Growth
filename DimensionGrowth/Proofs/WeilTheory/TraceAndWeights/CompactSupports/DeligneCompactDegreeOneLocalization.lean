/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactDegreeZeroWeights
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeCompactLocalization
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import TauCeti.Algebra.Homology.Embedding.MapExtend

/-! The localization step in Deligne, Weil II, proof of 3.3.1, p. 205.
For an extension to a proper ambient family the localization triangle restricts
the degree-one eigenvalues of its open part to the proper degree-one term
and the degree-zero boundary term. The latter is detected at finite-field
points of the boundary. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.Pretriangulated HomologicalComplex
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Comparison
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] (X : C)

/-- Compare the cohomology sheaf of the bounded-below derived functor on
a single object with its classical higher derived functor. -/
def boundedRightDerivedIso (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D n).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)) ≅
      (F.rightDerived n).obj X := by
  let I := injectiveResolution X
  let J : CochainComplex.Plus (InjectiveObject C) :=
    ⟨HomologicalComplex.liftObjectProperty _ I.cochainComplex (fun i ↦ inferInstance),0,
      (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C) _).1
        (inferInstanceAs (I.cochainComplex.IsStrictlyGE 0))⟩
  let B := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  let S : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj X,0,inferInstance⟩
  let a : S ⟶ B := ObjectProperty.homMk I.ι'
  have : IsIso (DerivedCategory.Plus.Q.map a) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) a
      ((CochainComplex.Plus.quasiIso_iff C a).mpr (inferInstanceAs (QuasiIso I.ι')))
  let e : F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj B) :=
    F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map a)) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app B)).symm
  refine (DerivedCategory.Plus.homologyFunctor D n).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app _ ≪≫
    HomologicalComplex.homologyMapIso (HomologicalComplex.mapExtendIso F I.cocomplex ComplexShape.embeddingUpNat) _ ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (j := n) rfl ≪≫
    (I.isoRightDerivedObj F n).symm
end Comparison

open DimensionGrowth.EndpointOrthogonality DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Localization
variable {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Y)
  {K Ω E : Type} [Field K] [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [Field E]
  (c : Spec (.of K) ⟶ Y) (g : Gal(Ω/K))
local notation "Sh" X:arg => Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{0} E)
local notation "P" => rationalGeometricPoint (Ω := Ω) c
local notation "D" => relativeDegree f E
local notation "T" i:arg F:arg => rationalStalkAction c (((D) i).obj F) g

/-- A nonzero eigenvector in relative degree i on the open contribution is
detected in degree i on the extension or in degree i−1 on the boundary. -/
theorem localization_eigenvalue (F : Sh X) (i : ℤ)
    [FiniteDimensional E ((P).sheafFiber.obj (((D) (i-1)).obj (openLocalization j F).X₃) : ModuleCat E)]
    {μ : E} (eig : (T i (openLocalization j F).X₁).HasEigenvalue μ) :
    (T (i-1) (openLocalization j F).X₃).HasEigenvalue μ ∨ (T i F).HasEigenvalue μ := by
  let R := (push f E).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let S := R.mapTriangle.obj (boundedLocalizationTriangle (openLocalization_shortExact j F))
  have hs := R.map_distinguished _ (boundedLocalizationTriangle_distinguished (openLocalization_shortExact j F))
  have Q := DerivedCategory.HomologySequence.exact₁ S hs (i-1) i
  have exactStalk := Q.map (P).sheafFiber
  have ex := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp exactStalk
  let u := rationalPointAutomorphism c g
  have natural {H I : Sh Y} (a : H ⟶ I) (x : ((P).sheafFiber.obj H : ModuleCat E)) :
      (P).sheafFiber.map a (u.sheafFiber.app H x) = u.sheafFiber.app I ((P).sheafFiber.map a x) :=
    (ConcreteCategory.congr_hom (u.sheafFiber.naturality a) x).symm
  exact eigenvalue_of_exact
    (U := ((P).sheafFiber.obj (((D) (i-1)).obj (openLocalization j F).X₃) : ModuleCat E))
    _ _ ex _ _ _ (natural _) (natural _) eig

end Localization

section Boundary
variable {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Y) [proper : IsProper f]
  {K E : Type} [Field K] [Fintype K] [Field E] (c : Spec (.of K) ⟶ Y)
local notation "Ω₀" => SeparableClosure K
local notation "P₀" => rationalGeometricPoint (Ω := Ω₀) c
local notation "Fr₀" => (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω₀)⁻¹
local notation "Sh" X:arg => Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{0} E)
local notation "R₁" F:arg => rationalStalkAction c (((push f E).rightDerived 1).obj F) Fr₀
local notation "R₀" F:arg => (push f E).obj F
local instance (L : FiniteGaloisIntermediateField K Ω₀) : Fintype L :=
  @Fintype.ofFinite L (Module.finite_of_finite K)

private theorem eigenvalue_back_of_stalkIso {Z : Scheme.{0}} (F G : Sh Z) (m : F ⟶ G)
    {L Ω : Type} [Field L] [Field Ω] [IsSepClosed Ω] [Algebra L Ω] (b : Spec (.of L) ⟶ Z) (g : Gal(Ω/L))
    [IsIso ((rationalGeometricPoint (Ω := Ω) b).sheafFiber.map m)] {ν : E}
    (eig : (rationalStalkAction b G g).HasEigenvalue ν) :
    (rationalStalkAction b F g).HasEigenvalue ν := by
  let p := rationalGeometricPoint (Ω := Ω) b
  let t := p.sheafFiber.map m
  have inj := (ModuleCat.mono_iff_injective t).mp (inferInstanceAs (Mono (p.sheafFiber.map m)))
  have surj := (ModuleCat.epi_iff_surjective t).mp (inferInstanceAs (Epi (p.sheafFiber.map m)))
  obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
  obtain ⟨x,eq⟩ := surj v
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := x) ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · apply inj
    have h := ConcreteCategory.congr_hom ((rationalPointAutomorphism b g).sheafFiber.naturality m) x
    change (rationalStalkAction b G g) (t x) = t ((rationalStalkAction b F g) x) at h
    rw [←h,map_smul,eq,Module.End.mem_eigenspace_iff.mp hv.1]
  · intro hx
    exact hv.2 (eq.symm.trans (hx ▸ map_zero t.hom))

include proper in
/-- Over a finite-field point, the degree-one compact contribution of an open
has eigenvalues from the proper extension or from an actual boundary point
after a finite extension. The degree-zero boundary stalk is finite-dimensional. -/
theorem compactDegreeOne_eigenvalue_or_boundary (F : Sh X)
    [FiniteDimensional E ((P₀).sheafFiber.obj ((R₀ (openLocalization j F).X₃)) : ModuleCat E)]
    {μ : E} (eig : (R₁ (openLocalization j F).X₁).HasEigenvalue μ) :
    (R₁ F).HasEigenvalue μ ∨ ∃ (L : FiniteGaloisIntermediateField K Ω₀) (b : Spec (.of L) ⟶ X),
      b ≫ f = Spec.algebraMap K L ≫ c ∧ b default ∉ Set.range j ∧
      (rationalStalkAction b F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₀)⁻¹).HasEigenvalue
        (μ ^ Module.finrank K L) := by
  let S := openLocalization j F
  let e (G : Sh X) (n : ℕ) := boundedRightDerivedIso (push f E) G n
  let e₀ := e S.X₃ 0 ≪≫ (push f E).rightDerivedZeroIsoSelf.app S.X₃
  have fd : FiniteDimensional E ((P₀).sheafFiber.obj ((relativeDegree f E (1-1)).obj S.X₃) : ModuleCat E) :=
    Module.Finite.equiv ((P₀).sheafFiber.mapIso e₀).toLinearEquiv.symm
  have input := rationalStalkAction_eigenvalue_of_mono c (e S.X₁ 1).inv _ eig
  obtain boundary|middle := localization_eigenvalue j f c Fr₀ F 1 input
  · right
    have ordinary := rationalStalkAction_eigenvalue_of_mono c e₀.hom _ boundary
    obtain ⟨L,b,hb,up⟩ := properDirectImage_eigenvalue_lifts f c S.X₃ ordinary
    let t := Spec.algebraMap L Ω₀ ≫ b
    have outside : t default ∉ Set.range j := by
      intro inside
      have zero := openLocalization_zero_on_open j t F inside
      have := ModuleCat.isZero_iff_subsingleton.mp zero
      obtain ⟨x,hx⟩ := up.exists_hasEigenvector
      exact hx.2 (Subsingleton.elim _ _)
    have : IsIso ((rationalGeometricPoint (Ω := Ω₀) b).sheafFiber.map S.g) :=
      openLocalization_boundary_isIso j t F outside
    refine ⟨L,b,hb,?_,eigenvalue_back_of_stalkIso F S.X₃ S.g b _ up⟩
    change b (Spec.algebraMap L Ω₀ default) ∉ _ at outside
    rwa [Subsingleton.elim (Spec.algebraMap L Ω₀ default) default] at outside
  · exact Or.inl (rationalStalkAction_eigenvalue_of_mono c (e F 1).hom _ middle)

include proper in
/-- The weight bound in the open-curve step of Weil II, 3.3.1.
Only stalks on the complementary locus enter the local hypothesis. -/
theorem compactDegreeOne_weights [CharZero E] (F : Sh X) (w : ℤ)
    [FiniteDimensional E ((P₀).sheafFiber.obj (R₀ (openLocalization j F).X₃) : ModuleCat E)]
    (ambient : eigenweightsLE (Fintype.card K) (w+1) (R₁ F))
    (closed : ∀ (L : FiniteGaloisIntermediateField K Ω₀) (b : Spec (.of L) ⟶ X),
      b ≫ f = Spec.algebraMap K L ≫ c → b default ∉ Set.range j →
      eigenweightsLE (Fintype.card L) w (rationalStalkAction b F (FiniteField.frobeniusAlgEquivOfAlgebraic L Ω₀)⁻¹)) :
    eigenweightsLE (Fintype.card K) (w+1) (R₁ (openLocalization j F).X₁) := by
  intro μ eig
  obtain middle|⟨L,b,overBase,outside,up⟩ := compactDegreeOne_eigenvalue_or_boundary j f c F eig
  · exact ambient μ middle
  obtain ⟨v,hv,alg,weights⟩ := closed L b overBase outside _ up
  rw [Module.card_eq_pow_finrank (K := K) (V := L), Nat.cast_pow] at weights
  exact ⟨v,by omega,weilWeight_of_pow (Nat.cast_nonneg _) (Module.finrank_pos (R := K) (M := L)) alg weights⟩

end Boundary
end DimensionGrowth.Deligne
