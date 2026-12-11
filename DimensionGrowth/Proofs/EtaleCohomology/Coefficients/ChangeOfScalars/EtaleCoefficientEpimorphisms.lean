/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientSquare
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleBoundaryNeighbourhoods
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-! Epimorphisms of étale coefficient sheaves arising from quotient
coefficient rings. On restricting to a common scalar ring their
underlying maps on sections and their local surjectivity agree. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ChangeOfRings TensorProduct
namespace DimensionGrowth.EtaleLinearHom

variable {X : Scheme.{0}} {A R L : Type} [CommRing A] [CommRing R] [CommRing L]

abbrev geometricStalks (X : Scheme.{0}) (R : Type) [CommRing R] (x : X) :=
  (Scheme.pointSmallEtale (EtaleCompactSections.geometricPoint x)).sheafFiber (A := ModuleCat.{0} R)

theorem geometricStalks_conservative :
    JointlyReflectIsomorphisms (geometricStalks X R) where
  isIso f tests := by
    apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
      (ModuleCat.{0} R)).isIso_iff f).mpr
    rintro ⟨_,⟨x⟩⟩
    exact tests x

/-- Forgetting the module coefficients preserves exactness on the
small étale site with small stalk modules, as checked on its geometric
points. -/
theorem shortExact_underlyingAbelian (S : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} R)))
    (exact : S.ShortExact) :
    (S.map (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}))).ShortExact := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    AddCommGrpCat.{0}).shortExact_iff _).mpr
  intro t
  let Φ := t.obj
  let U := forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (Φ.sheafFiberCompIso U).symm)
    ((exact.map_of_exact (Φ.sheafFiber (A := ModuleCat.{0} R))).map_of_exact U)

variable (s : R →+* L) (surj : Function.Surjective s)

include surj in
private theorem quotientModuleMap_surjective {M : ModuleCat.{0} R} {N : ModuleCat.{0} L}
    (v : M ⟶ (ModuleCat.restrictScalars s).obj N) [IsIso (extendModuleMap s v)] :
    Function.Surjective v := by
  let := s.toAlgebra
  intro y
  obtain ⟨w,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (extendModuleMap s v)).mp inferInstance).surjective
    (show N from y)
  induction w using TensorProduct.inductionOn with
  | add u w hu hw =>
    obtain ⟨x,hx⟩ := hu
    obtain ⟨x',hx'⟩ := hw
    exact ⟨x+x', (v.hom.map_add _ _).trans ((congrArg₂ (·+·) hx hx').trans
      ((extendModuleMap s v).hom.map_add _ _).symm)⟩
  | tmul c x =>
    obtain ⟨r,rfl⟩ := surj (show L from c)
    refine ⟨r • x, (extendModuleMap_one s v _).symm.trans ?_⟩
    apply congrArg (fun w ↦ (extendModuleMap s v) w)
    change (1 : L) ⊗ₜ[R] (r • x) = s r ⊗ₜ[R] x
    rw [← TensorProduct.smul_tmul]
    change (s r * 1) ⊗ₜ[R] x = _
    rw [mul_one]

variable {F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)}
  {G : Sheaf X.smallEtaleTopology (ModuleCat.{0} L)}
  (v : F ⟶ (restrictCoeff X s).obj G)

include surj in
/-- Base change along a surjective coefficient homomorphism gives an
epimorphic semilinear reduction before taking cohomology. -/
theorem quotientSheafMap_epi [IsIso (extendSheafMap s v)] : Epi v := by
  apply (geometricStalks_conservative.jointlyReflectEpimorphisms.epi_iff v).mpr
  intro x
  let Φ := Scheme.pointSmallEtale (EtaleCompactSections.geometricPoint x)
  let e := (Φ.sheafFiberCompIso (ModuleCat.restrictScalars.{0} s)).app G
  let a := semilinearStalkMap s v Φ
  have : IsIso (extendModuleMap s a) := semilinearStalkMap_baseChange s v Φ
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro y
  obtain ⟨z,hz⟩ := quotientModuleMap_surjective s surj a (e.hom y)
  exact ⟨z, e.toLinearEquiv.injective hz⟩

variable (h : A →+* R) (l : A →+* L) (comm : s.comp h = l)

/-- The maps on the same sheaves, with all levels viewed over the
common integral coefficient ring. -/
def restrictTriangleMap : (restrictCoeff X h).obj F ⟶ (restrictCoeff X l).obj G := by
  let e := (ModuleCat.restrictScalarsComp'.{0} h s l comm.symm).symm
  let t : (restrictCoeff X h).obj ((restrictCoeff X s).obj G) ⟶ (restrictCoeff X l).obj G :=
    ⟨{ app := fun U ↦ e.hom.app (G.obj.obj U)
       naturality := fun _ _ f ↦ e.hom.naturality (G.obj.map f) }⟩
  exact (restrictCoeff X h).map v ≫ t

theorem restrictTriangleMap_epi [Epi v] : Epi (restrictTriangleMap s v h l comm) := by
  have : Sheaf.IsLocallySurjective v := (Sheaf.isLocallySurjective_iff_epi' (φ := v)).mpr inferInstance
  have : Sheaf.IsLocallySurjective (restrictTriangleMap s v h l comm) :=
    ⟨fun y ↦ Presheaf.imageSieve_mem X.smallEtaleTopology v.hom y⟩
  infer_instance

end DimensionGrowth.EtaleLinearHom
