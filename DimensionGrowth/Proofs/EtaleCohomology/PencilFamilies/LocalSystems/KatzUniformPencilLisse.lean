/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilCoefficientLine
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Estimates.KatzUniformDirectImageOpen
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilTwistedStrata
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilSpecialization

/-! Uniform exceptional parameters for the quadric–cubic pencil in Katz,
Corollary 14. The bound is chosen on the integral universal family. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleSpecialization
attribute [local instance] moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local instance uniformPencilWeakSheafify (Z : Scheme.{0}) (U : Z.Etale) (R : Type) [Ring R] :
    HasWeakSheafify (Z.smallEtaleTopology.over U) (ModuleCat.{1} R) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R U
  inferInstance

/-- An arithmetic open on which the entire finite cyclic tower and
all finite coefficient twists are locally constant with finite-type values. -/
@[expose] def twistsLisseOn {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r) (D : Polynomial k) : Prop :=
  ∀ i level : ℕ, let m := 2^(level+1)
    IsFiniteTypeLocallyConstant.{1,0,1,0} (ZMod m) (parameterOpen D).smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (ZMod m) (parameterInclusion D)).obj (cyclicProperLevel P.projection m i)) ∧
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[2] R] (θ : AddChar k R),
      ((arithmeticPullback (parameterInclusion D) (ModuleCat.{0} R)).obj
        (P.finiteTwistedSheaf i level R θ)).IsLocallyConstantIn _ (ModuleCat.isFG R)

/-- One degree bound for every pencil of the given multidegree over every finite
field. A single exceptional polynomial works for all characters, coefficient
precisions and cohomological degrees. -/
theorem pencilTwistsLisse_uniform (n r b : ℕ) (ds : Fin (r+1) → Fin (b+1)) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (P : ProjectivePencil k n r),
      (∀ j, (P.pencilEquations j).IsHomogeneous (ds j)) →
      ∃ D : Polynomial k, D ≠ 0 ∧ D.natDegree ≤ N ∧ P.twistsLisseOn D := by
  let f := Marmon.universalProjection (n := n+1) ds
  obtain ⟨N,all⟩ := properAffine_boundedLineLisse f 2 MvPolynomial.totalDegree
  refine ⟨N,fun k _ _ P hom ↦ ?_⟩
  let φ := Marmon.specializeCoefficients (b := b) P.pencilEquations
  let g := Spec.map (CommRingCat.ofHom φ)
  obtain ⟨D,nz,deg,lc⟩ := all k φ (P.pencilCoefficient_natDegree (b := b))
  obtain ⟨h,sq⟩ := P.coefficientLine_cartesian ds hom
  have residual (i : ℕ) := isFiniteTypeLocallyConstant_congr _ _
    (((etaleModuleInverseImageCompIso.{0,0} (ZMod 2) (parameterInclusion D) g).app (cyclicProperLevel f 2 i)) ≪≫
      (etaleModuleInverseImage.{0,0} (ZMod 2) (parameterInclusion D)).mapIso
        (cyclicProperBaseChangeIso f g h P.projection sq 2 i)) (lc i)
  have tower := properLine_towerLisse_of_residue P.projection 2 D residual
  refine ⟨D,nz,deg,fun i level ↦ ⟨(tower level i).2,fun R _ _ θ ↦ ?_⟩⟩
  apply P.finiteTwistedSheaf_lisse i level θ _
  exact towerLevel_finiteLisse_of_cyclic 2 P.projection (parameterInclusion D) i level (tower level i).2

/-- The degree of the exceptional locus is bounded in terms of the original ambient dimension,
uniformly in the coefficients. -/
theorem quadricCubic_twistsLisse_uniform (n : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k]
      (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3),
      ∃ D : Polynomial k, D ≠ 0 ∧ D.natDegree ≤ N ∧ (quadricCubic q f v hq hf).twistsLisseOn D := by
  let ds : Fin 3 → Fin 4 := ![2,3,1]
  obtain ⟨N,hN⟩ := pencilTwistsLisse_uniform n 2 3 ds
  refine ⟨N,fun k _ _ q f v hq hf ↦ hN k _ ?_⟩
  let P := quadricCubic q f v hq hf
  intro j
  fin_cases j
  · exact hq.map Polynomial.C
  · exact hf.map Polynomial.C
  · exact (P.homH.map Polynomial.C).sub ((P.homD.map Polynomial.C).C_mul Polynomial.X)

end DimensionGrowth.Katz.ProjectivePencil
