/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneFiniteProperModel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ClosedFibreCohomologyRestriction

/-! Closed fibres of the plane's finite proper models after local base change. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology Stacks.Cohomology.ZModSheaf
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 900000
variable (k : Type) [Field k] [NeZero (2 : k)]
local notation "A" => Polynomial k
local notation "g" => (projectiveLine (Polynomial k) ↘ Spec (CommRingCat.of (Polynomial k)))
variable {V : Scheme.{0}} (t : V ⟶ projectiveLine (Polynomial k)) [IsFinite t]
variable (R : Type) [CommRing R] [IsLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (b : Spec (.of R) ⟶ Spec (.of (Polynomial k)))
local notation "p" => pullback.fst b (t ≫ (g))

/-- Over any local parameter ring with separably closed residue field, the
closed fibre of the base-changed proper model has binary-power cohomological
dimension at most two. This uses the actual inclusion in Stacks 0A3S. -/
theorem fourierFiniteProperModel_closedFibreBound (a : ℕ) :
    FourierAnnihilatorBound (closedFibre R (p)) (2^a) 2 := by
  let u : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec (.of R) := residueFieldPoint R
  let φ : k →+* IsLocalRing.ResidueField R := (Spec.preimage (u ≫ b ≫ Spec.algebraMap k A)).hom
  have : NeZero (2 : IsLocalRing.ResidueField R) := ⟨fun eq ↦ NeZero.ne (2 : k)
    (φ.injective (by simpa only [map_ofNat, map_zero] using eq))⟩
  let e : closedFibre R (p) ≅ pullback (t ≫ (g)) (u ≫ b) := pullbackSymmetry (p) u ≪≫ pullbackRightPullbackFstIso b (t ≫ (g)) u ≪≫
    pullbackSymmetry (u ≫ b) (t ≫ (g))
  exact (fourierFiniteProperModel_geometricFibreBound k t (Ω := IsLocalRing.ResidueField R) (u ≫ b) a).finite e.hom

/-- The closed-fibre terms of the restriction comparison above degree two
vanish for every sheaf killed by a fixed power of two on the local model. -/
theorem fourierFiniteProperModel_closedRestrictionTarget (a q : ℕ) (high : 2 < q)
    (F : Sheaf (pullback b (t ≫ (g))).smallEtaleTopology AddCommGrpCat.{1})
    (ann : 2^a • 𝟙 F = 0) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (closedFibreInclusion R (p))).obj F) q) := by
  let U := etaleAbelianInverseImage.{0,0} (closedFibreInclusion R (p))
  have : U.Additive := etaleAbelianInverseImage_additive.{0,0} _
  exact fourierFiniteProperModel_closedFibreBound k t R b a (U.obj F) (coefficientAnnihilator_map U ann) q high

section Henselian
variable (S : Type) [CommRing S] [HenselianLocalRing S] [IsSepClosed (IsLocalRing.ResidueField S)]
    (v : Spec (.of S) ⟶ Spec (.of (Polynomial k)))
local notation "Y" => pullback v (t ≫ (g))
local notation "h" => pullback.fst v (t ≫ (g))
local notation "i₀" => closedFibreInclusion S (h)

/-- For every binary-power coefficient on a proper plane model over a
henselian local ring with separably closed residue field, comparison in
all degrees follows from two degrees on the restrictions of injectives. -/
theorem fourierFiniteProperModel_henselianComparison (a : ℕ)
    (low : ∀ (I : SheafOfModules.{1} (zmodRingSheaf.{1} (Y).smallEtaleTopology (2^a))), Injective I →
      ∀ q ∈ ({1,2} : Finset ℕ), Subsingleton (Sheaf.H.{1}
        ((etaleAbelianInverseImage.{0,0} (i₀)).obj ((SheafOfModules.toSheaf _).obj I)) q))
    (q : ℕ) (F : Sheaf (Y).smallEtaleTopology AddCommGrpCat.{1}) (ann : 2^a • 𝟙 F = 0) :
    Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} (i₀) F q) := by
  apply bijective_etaleCohomologyRestrictionMap_closedFibre_of_injective S (h) (2^a) _ q F
    (by simpa only [natCast_zsmul] using ann)
  intro I inj n pos
  by_cases high : 2 < n
  · apply fourierFiniteProperModel_closedRestrictionTarget k t S v a n high
    have zero : (((2^a : ℕ) : ℤ) • 𝟙 ((SheafOfModules.toSheaf _).obj I)) = 0 := by
      rw [zsmul_id_eq_zero_iff]
      intro W x
      rw [natCast_zsmul]
      exact nsmul_toSheaf_eq_zero.{1,1} (Y).smallEtaleTopology (2^a) I W x
    simpa only [natCast_zsmul] using zero
  · apply low I inj n
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end Henselian
end DimensionGrowth
