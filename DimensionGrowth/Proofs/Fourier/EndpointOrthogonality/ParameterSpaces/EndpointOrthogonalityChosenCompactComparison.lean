/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCubeModelComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperRefinementBaseChange

/-! On an arbitrary pair of chosen compactifications the only
base-change comparisons needed are those of the two graph projections. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K R : Type} [Field K] [CommRing R] {U : Scheme.{0}} {f : U ⟶ Spec (.of K)}
  (A B : TauCeti.Compactification f)
  {J : Type*} [Category* J] (F : J ⥤ ModSheaf U R)
  (ann : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj t) = 0)

include ann in
/-- Tag 095T on morphisms to the two chosen models compares their compact
modules. The common open may be reducible, empty, or nonreduced. -/
theorem compactModels_of_baseChange
    (left : ∀ {Z : Scheme.{0}} (h : Z ⟶ A.Xbar) [IsProper h], CohomologyCommutesWithBaseChange.{0,0} h)
    (right : ∀ {Z : Scheme.{0}} (h : Z ⟶ B.Xbar) [IsProper h], CohomologyCommutesWithBaseChange.{0,0} h)
    (d : ℕ) : Nonempty (F ⋙ fourierCompactModuleFunctor A.j R d ≅ F ⋙ fourierCompactModuleFunctor B.j R d) := by
  obtain ⟨Z,k,_,_,_,a,_,b,_,wi,wj⟩ := exists_sharedCompactGraph A.p B.p A.j B.j
    (A.obj.ι_π.trans B.obj.ι_π.symm)
  let l := a ≫ pullback.fst A.p B.p
  let r := b ≫ pullback.fst B.p A.p
  let e := properRefinementModules_of_baseChange k A.j l (sharedOpen_isPullback k A.j l wi) (left l) F ann A.p d
  let e' := properRefinementModules_of_baseChange k B.j r (sharedOpen_isPullback k B.j r wj) (right r) F ann B.p d
  exact ⟨e.symm ≪≫ e'⟩

end DimensionGrowth.EndpointOrthogonality
