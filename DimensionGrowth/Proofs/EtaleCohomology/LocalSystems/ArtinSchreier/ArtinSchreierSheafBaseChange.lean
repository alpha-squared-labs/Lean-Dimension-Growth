/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafCoefficientStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSemilinearBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleBoundaryNeighbourhoods

/-! Compatible change of a character changes its entire étale line
sheaf by scalar extension. The map is the actual one induced on the
weighted translation images of the covering. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical
namespace DimensionGrowth.ArtinSchreierTwist
open EtaleLinearHom

variable {k A R L : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [CommRing R] [CommRing L] (h : R →+* L) (r : A) (et : Algebra.Etale A (Cover k r))
  (θ : AddChar k R) (η : AddChar k L) (compat : ∀ a, h (θ a) = η a)
local notation "v" => changeCharacterSheaf h r et θ η compat

theorem characterBaseChange_geometric {Ω : Type} [Field Ω] [IsSepClosed Ω] (f : A →+* Ω) :
    IsIso ((sitePointOf f).sheafFiber.map (extendSheafMap h v)) := by
  let := (f.comp (algebraMap k A)).toAlgebra
  have base (a : k) : f (algebraMap k A a) = algebraMap k Ω a := rfl
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  let x : Fibre k (f r) := ⟨z,hz⟩
  let b := characterStalkEvaluation r et θ f base x
  let c := characterStalkEvaluation r et η f base x
  let w := semilinearStalkMap h v (sitePointOf f)
  have one : w (b.symm 1) = c.symm 1 := by
    apply c.injective
    exact (changeCharacterStalk_evaluate h r et θ η compat f base x (b.symm 1)).trans
      ((congrArg h (b.apply_symm_apply _)).trans (h.map_one.trans (c.apply_symm_apply 1).symm))
  have iso : IsIso (extendModuleMap h w) := extendModuleMap_isIso_of_bases h w
    ((Module.Basis.singleton Unit R).map b.symm) ((Module.Basis.singleton Unit L).map c.symm)
    (fun j ↦ by simpa only [Module.Basis.map_apply,Module.Basis.singleton_apply] using one)
  rw [← extendSheafMap_stalk h v (sitePointOf f)]
  change IsIso ((extendScalarsStalk h _ (sitePointOf f)).hom ≫ extendModuleMap h w)
  infer_instance

/-- This includes nonflat coefficient changes and reduction to precision zero. -/
instance characterBaseChange_isIso : IsIso (extendSheafMap h v) := by
  let S := Spec (CommRingCat.of A)
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms
    (ModuleCat.{0} L)).isIso_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  let Ω := SeparableClosure (S.residueField x)
  let p := EtaleCompactSections.geometricPoint x
  let f : A →+* Ω := (Spec.preimage p).hom
  exact Eq.mp (congrArg (fun z : Spec (.of Ω) ⟶ S ↦
    IsIso ((Scheme.pointSmallEtale z).sheafFiber.map (extendSheafMap h v))) (Spec.map_preimage p))
    (characterBaseChange_geometric h r et θ η compat f)

end DimensionGrowth.ArtinSchreierTwist
