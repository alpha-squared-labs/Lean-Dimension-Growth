/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleInjectiveModuleUnderlying
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCohomologyScalars

/-! Over a separably closed point the actual higher direct image of an étale
module sheaf computes the abelian cohomology of its underlying sheaf. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {X : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
local notation "Ab" => AddCommGrpCat.{0}
local notation "D" => forget₂ M Ab
local notation "J" => X.smallEtaleTopology
local notation "Γ" => (sheafSections (J) M).obj (op (baseObject X))

/-- Derived module sections, viewed as abelian groups, are the sheaf cohomology
of the underlying abelian sheaf. -/
def geometricModuleDerivedSections (F : Sheaf (J) M) (d : ℕ) :
    (D).obj (((Γ).rightDerived d).obj F) ≅ AddCommGrpCat.of (Sheaf.H.{0} (underlyingAbelian F) d) := by
  let U := sheafCompose (J) D
  have : U.PreservesHomology := ((Functor.exact_tfae U).out 1 3).mp
    (fun S h ↦ EtaleLinearHom.shortExact_underlyingAbelian S h)
  let I := InjectiveResolution.of F
  let A := (U.mapHomologicalComplex _).obj I.cocomplex
  let ι : U.obj F ⟶ A.X 0 := U.map (I.ι.f 0)
  have : Mono ι := U.map_mono (I.ι.f 0)
  have w : ι ≫ A.d 0 1 = 0 := by
    change U.map (I.ι.f 0) ≫ U.map _ = 0
    rw [← U.map_comp,I.ι_f_zero_comp_complex_d,U.map_zero]
  have h₀ : (ShortComplex.mk ι (A.d 0 1) w).Exact := I.exact₀.map U
  have hpos (j : ℕ) : A.ExactAt (j+1) := (I.cocomplex_exactAt_succ j).map U
  let e := Sheaf.H'.addEquivHomologyOfResolution ι w h₀ hpos (baseObject X)
    (fun j k ↦ injectiveModuleUnderlying_acyclic R (I.cocomplex.X j) k (baseObject X)) d
  let t : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  let C := ((Γ).mapHomologicalComplex _).obj I.cocomplex
  exact (D).mapIso (I.isoRightDerivedObj (Γ) d) ≪≫ ((C.sc d).mapHomologyIso D).symm ≪≫
    e.symm.toAddCommGrpIso ≪≫ Sheaf.cohomologyPresheafObjIsoH (underlyingAbelian F) d t

variable {K : Type} [Field K] [IsSepClosed K]
local notation "B" => Spec (.of K)
local notation "point" => Scheme.pointSmallEtale (𝟙 B)

/-- The geometric stalk of the actual module higher direct image, with its
additive group, computes the cohomology of the original underlying sheaf. -/
def geometricPointModuleHigher (p : X ⟶ B) (F : Sheaf (J) M) (d : ℕ) :
    (D).obj ((point).sheafFiber.obj (((EtaleBaseChange.push p R).rightDerived d).obj F)) ≅
      AddCommGrpCat.of (Sheaf.H.{0} (underlyingAbelian F) d) :=
  (D).mapIso (EtaleBaseChange.pointHigherPush p F d) ≪≫ geometricModuleDerivedSections F d

/-- Vanishing of the additive cohomology kills the higher direct image itself
on a separably closed field. -/
theorem geometricModuleHigher_isZero (p : X ⟶ B) (F : Sheaf (J) M) (d : ℕ)
    (van : Subsingleton (Sheaf.H.{0} (underlyingAbelian F) d)) :
    IsZero (((EtaleBaseChange.push p R).rightDerived d).obj F) := by
  have pts := Scheme.isConservative_pointSmallEtale (fun _ : Unit ↦ 𝟙 B) (by
    ext s
    simp)
  apply ((pts.jointlyReflectIsomorphisms M).isZero_iff).mpr
  rintro ⟨_,⟨i⟩⟩
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact (geometricPointModuleHigher p F d).addCommGroupIsoToAddEquiv.injective.subsingleton

end DimensionGrowth.EndpointOrthogonality
