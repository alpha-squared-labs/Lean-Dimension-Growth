/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveSchemePermutation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZeroBaseChange.TraceDegreeSmallEtale
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.IntegralDirectImageAcyclic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstantFiltration

/-! Odd-degree descent on the covering scheme at the coefficient and Ext
universes used for the affine bound. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab₁" => AddCommGrpCat.{1}

section
variable {X U Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (f : Y ⟶ U) [IsFinite f]
local notation "E" => Stacks.EtaleCohomology.extensionByZero.{0,0} j
local notation "P" => etaleAbelianDirectImage.{0,0} f
local notation "Λ" => AddCommGrpCat.of (ULift.{1} (ZMod 2))
local notation "C" => (constantSheaf Y.smallEtaleTopology Ab₁).obj (Λ)

/-- Exact finite direct image and extension by zero preserve the vanishing
in a fixed degree through any filtration by constant binary quotients. -/
theorem fourierOpen_filteredSchemeImage (q : ℕ)
    (van : Subsingleton (Sheaf.H.{1} ((E).obj ((P).obj (C))) q)) (length : ℕ)
    (M : Sheaf Y.smallEtaleTopology Ab₁) (s : HasConstantFiltration (Λ) length M) :
    Subsingleton (Sheaf.H.{1} ((E).obj ((P).obj M)) q) := by
  let A := (P) ⋙ (E)
  have := Stacks.EtaleCohomology.extensionByZero_exact.{0,0} j
  have : PreservesFiniteColimits (P) := preservesFiniteColimits_etaleAbelianDirectImage_of_isIntegralHom.{0,0} f
  let H := Sheaf.functorH.{1} X.smallEtaleTopology q
  induction length generalizing M with
  | zero => exact AddCommGrpCat.isZero_iff_subsingleton.mp ((A ⋙ H).map_isZero s)
  | succ length ih =>
    obtain ⟨T, exactT, ⟨mid⟩, prev, ⟨quot⟩⟩ := s
    have left := ih T.X₁ prev
    let right := ((A ⋙ H).mapIso quot).addCommGroupIsoToAddEquiv
    let target := ((A ⋙ H).mapIso mid).addCommGroupIsoToAddEquiv
    have ex := exactT.map_of_exact A
    refine ⟨fun x y ↦ target.symm.injective ?_⟩
    have middle (z : Sheaf.H.{1} (A.obj T.X₂) q) : z = 0 := by
      obtain ⟨w,hw⟩ := Sheaf.H.longSequence_exact₂ ex (n := q) z (right.injective (van.elim _ _))
      exact hw.symm.trans ((congrArg _ (left.elim w 0)).trans (map_zero _))
    exact (middle _).trans (middle _).symm

/-- The odd trace splits binary sheaves, so one constant-coefficient group
on the splitting cover controls the original local system in that degree. -/
theorem fourierOpen_schemeOddDescent [Etale f] (n : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f n]
    (G : Sheaf U.smallEtaleTopology Ab₁) (ann : 2 • 𝟙 G = 0) (odd : Odd n) (length : ℕ)
    (s : HasConstantFiltration (Λ) length ((etaleAbelianInverseImage.{0,0} f).obj G)) (q : ℕ)
    (constant : Subsingleton (Sheaf.H.{1} ((E).obj ((P).obj (C))) q)) :
    Subsingleton (Sheaf.H.{1} ((E).obj G) q) := by
  obtain ⟨r,hr⟩ := exists_unit_comp_eq_nsmul_of_finiteEtale f n G
  have hdeg : n • 𝟙 G = 𝟙 G := by
    obtain ⟨k,hk⟩ := odd
    rw [hk, add_nsmul, mul_nsmul, ann, nsmul_zero, one_nsmul, zero_add]
  let ret : Retract G ((P).obj ((etaleAbelianInverseImage.{0,0} f).obj G)) :=
    ⟨(etaleAbelianInverseImageDirectImageAdj.{0,0} f).unit.app G, r, hr.trans hdeg⟩
  let T := ret.map ((E) ⋙ Sheaf.functorH.{1} X.smallEtaleTopology q)
  let inject := (AddCommGrpCat.mono_iff_injective T.i).mp (mono_of_mono_fac T.retract)
  have van := fourierOpen_filteredSchemeImage j f q constant length _ s
  exact ⟨fun x y ↦ inject (van.elim _ _)⟩
end

section
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)] (D : Polynomial K) (nz : D ≠ 0)
    {Y : Scheme.{0}} (f : Y ⟶ parameterOpen D) [IsFinite f] [Etale f]
    (n : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f n]
local notation "E" => Stacks.EtaleCohomology.extensionByZero.{0,0} (parameterInclusion D)
local notation "P" => etaleAbelianDirectImage.{0,0} f
local notation "Λ" => AddCommGrpCat.of (ULift.{1} (ZMod 2))

include nz n in
/-- Finite scheme direct image followed by extension by zero is acyclic
above degree one on every sheaf filtered by constant binary quotients. -/
theorem fourierAffineLine_filteredSchemeImageHigher (d : ℕ) (length : ℕ)
    (M : Sheaf Y.smallEtaleTopology Ab₁) (s : HasConstantFiltration (Λ) length M) :
    Subsingleton (Sheaf.H.{1} ((E).obj ((P).obj M)) (d+2)) :=
  fourierOpen_filteredSchemeImage _ f _ (fourierAffineLine_schemeConstantHigher D nz f n 1 d) length M s

include nz in
/-- The trace of an odd finite étale scheme map splits the original large
binary sheaf. Only its pullback to the covering scheme needs a filtration. -/
theorem fourierAffineLine_schemeOddDescent (G : Sheaf (parameterOpen D).smallEtaleTopology Ab₁)
    (ann : 2 • 𝟙 G = 0) (odd : Odd n) (length : ℕ)
    (s : HasConstantFiltration (Λ) length ((etaleAbelianInverseImage.{0,0} f).obj G)) (d : ℕ) :
    Subsingleton (Sheaf.H.{1} ((E).obj G) (d+2)) :=
  fourierOpen_schemeOddDescent _ f n G ann odd length s _ (fourierAffineLine_schemeConstantHigher D nz f n 1 d)
end

end DimensionGrowth
