/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCompactFiniteness
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualExact
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal

/-! The actual compact Euler characteristic on a punctured line defines
an integral additive invariant on the Grothendieck group of any one
finite monodromy quotient on that open. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti
open scoped MonoidAlgebra
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S G : Type} [Field S] [Group G] [Finite G]

omit [Finite G] in
/-- The linear maps and exactness on underlying spaces of a short exact
sequence in FDRep, with the equivariance used by generic geometric descent. -/
theorem residualSequence_maps {T : ShortComplex (FDRep S G)} (hT : T.ShortExact) :
    ∃ (f : T.X₁ →ₗ[S] T.X₂) (g : T.X₂ →ₗ[S] T.X₃),
      (∀ h v, f (T.X₁.ρ h v) = T.X₂.ρ h (f v)) ∧
      (∀ h v, g (T.X₂.ρ h v) = T.X₃.ρ h (g v)) ∧
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  let F := forget₂ (FDRep S G) (Rep S G) ⋙ forget₂ (Rep S G) (ModuleCat S)
  have h := hT.map_of_exact F
  refine ⟨(F.map T.f).hom,(F.map T.g).hom,?_,?_,h.moduleCat_injective_f,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact,h.moduleCat_surjective_g⟩
  · intro b v
    exact ConcreteCategory.congr_hom ((forget (FGModuleCat S)).congr_map (T.f.comm b)) v
  · intro b v
    exact ConcreteCategory.congr_hom ((forget (FGModuleCat S)).congr_map (T.g.comm b)) v

variable [Finite S] [CharP S 2] {K : Type} [Field K] [IsAlgClosed K]
    {U : Scheme.{0}} [IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
    (π : GeometricGroup K →* G) (desc : (curveGenericMonodromy K j).toMonoidHom.ker ≤ π.ker)
    (continuous : IsOpen (π.ker : Set (GeometricGroup K)))

include desc continuous in
/-- Every finite representation of this quotient is realized on the same
geometric open, including all subobjects and exact sequences. -/
def quotientResidualSystem (A : FDRep S G) :
    GenericCurveLocalSystem K j (A.ρ.comp π) := by
  have : Finite A := Module.finite_of_finite S
  apply Classical.choice
  apply (genericCurveLocalSystem_iff K j (A.ρ.comp π)).mpr
  constructor
  · intro a ha
    change A.ρ (π a) = 1
    rw [show π a = 1 from desc ha, map_one]
  · intro v
    let ρ : Representation S (GeometricGroup K) A := A.ρ.comp π
    apply Subgroup.isOpen_mono (H₂ := Representation.stabilizer ρ v) _ continuous
    intro a ha
    change A.ρ (π a) v = v
    rw [show π a = 1 from ha, map_one]
    rfl

variable [NeZero (2 : K)]
local notation "M" A:arg => quotientResidualSystem j π desc continuous A

include j π desc continuous in
/-- On a finite quotient unramified on the original open, compact Euler
extends to the integral Grothendieck group in the original binary coefficients. -/
def quotientCompactEulerK0 : ExactK0 (finiteModulesExactStructure S[G]) →+ ℤ :=
  liftFDRepK0 (fun A : FDRep S G ↦ (M A).compactEuler) fun T hT ↦ by
    obtain ⟨f,g,ef,eg,inj,ex,onto⟩ := residualSequence_maps hT
    exact ((M T.X₁).compactEuler_exact (M T.X₂) (M T.X₃) f g (fun h ↦ ef (π h)) (fun h ↦ eg (π h))
      inj ex onto (fun d _ ↦ (M T.X₁).compactFinite d) (fun d _ ↦ (M T.X₃).compactFinite d)).2

/-- Evaluation on an actual class recovers the compact Euler characteristic
of any sheaf realizing this representation on the same open. -/
theorem quotientCompactEulerK0_of (A : FDRep S G) (L : GenericCurveLocalSystem K j (A.ρ.comp π)) :
    letI : Module.Finite S[G] (Representation.asModule A.ρ) := Module.Finite.of_restrictScalars_finite S S[G] _
    quotientCompactEulerK0 j π desc continuous (ExactK0.of (FGModuleCat.of S[G] (Representation.asModule A.ρ))) =
      L.compactEuler := by
  let := Module.Finite.of_restrictScalars_finite S S[G] (Representation.asModule A.ρ)
  unfold quotientCompactEulerK0
  rw [liftFDRepK0_of]
  exact (M A).compactEuler_eq L
end DimensionGrowth.Fourier
