/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzOrderRowQuotient
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilMemberBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilChartApplications

/-! The open-row input for the common Katz and `Claim.allGeometricSections` chart of the
quadric–cubic pencil. Parameter degree two uses the arithmetic character
order theorem at every positive precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open ProjectivePencil EtaleCompactSections BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {k : Type} [Field k] [Fintype k] {n : ℕ} (Q F : Poly k (n+1)) (v : Vec k n)
  (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Ω" => Alg k
local notation "g₀" => Spec.algebraMap (Ω) (Polynomial (Ω))
local notation "line" => Spec (.of (Polynomial (Ω)))
local notation "P₀" => quadricCubic (geometric Q) (geometric F) (extendVec (algebraMap k (Ω)) v) (hq.map _) (hf.map _)
local notation "Rₘ" m:arg => characterOrderLevel ι ψ (m+1)

/-- A common regular open on the geometric chart for all the positive
precisions and all the proper degrees at or above the threshold. -/
def GeometricPencilOpen (b : ℕ) : Prop :=
  ∃ (Z U : Scheme.{0}) (i : Z ⟶ (line)) (u : U ⟶ (line)),
    IsClosedImmersion i ∧ IsFinite (i ≫ (g₀)) ∧ IsOpenImmersion u ∧ Nonempty U ∧
    Set.range u.base = (Set.range i.base)ᶜ ∧
    ∀ m q : ℕ, n-2+b ≤ q → ∃ T : ModuleCat.{1} (Rₘ m), Module.Finite (Rₘ m) T ∧
      Nonempty ((etaleModuleInverseImage.{0,0} (Rₘ m) u).obj (properCoefficientRow (P₀).projection (Rₘ m) q) ≅
        (constantSheaf U.smallEtaleTopology (ModuleCat.{1} (Rₘ m))).obj T)

/-- Every required compact degree on the affine chart follows from the
geometric open and its member bounds. -/
theorem pencilChart_of_geometricOpen {b : ℕ} (width : 4 ≤ n) (cap : b ≤ n-3)
    (large : (quadricCubic_finiteTwistedLine_uniform n).choose < ringChar k)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (members : ∀ t : Alg k, (quadricCubic Q F v hq hf).memberGeometry t (n-3) b)
    (hyp : GeometricPencilOpen Q F v hq hf ι ψ b)
    (d : ℕ) (hd : n-2+b < d) : Subsingleton (pencilChartCompact Q F v hq hf odd ι ψ d) := by
  obtain ⟨Z,U,i,u,ci,fin,ou,ne,bd,triv⟩ := hyp
  have geom := memberGeometry_baseChange (quadricCubic Q F v hq hf) (P₀)
    (quadricCubic_parameterCartesian (K := Alg k) Q F v hq hf).choose_spec (n-3) b members
  let B := BigEtaleSite.containing (line)
  obtain ⟨o⟩ := Stacks.ArtinSchreier.nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)
  have : LocallyOfFiniteType (g₀) := locallyOfFiniteType_specPolynomial (Ω)
  let L : CompactificationOf (Over.mk (g₀)) := Nonempty.some IsCofiltered.nonempty
  let M : CompactificationOf (Over.mk ((P₀).projection ≫ (g₀))) := Nonempty.some IsCofiltered.nonempty
  apply ModuleCat.isZero_iff_subsingleton.mp
  apply pencilChartCompact_of_properRows Q F v hq hf ι ψ B o odd nt M L (n-2+b) i u bd _ d hd
  intro m
  cases m with
  | zero => exact properPencilRowConditions_zero ι ψ B o _ L u _
  | succ m =>
    have eq : n-3+b+1 = n-2+b := by omega
    rw [← eq]
    exact quadricCubic_properRows_of_open ι ψ m Q F v hq hf B o large odd nt L u (n-3) b cap geom
      (fun q h ↦ triv m q (eq ▸ h))

/-- This input is quantified on the original pencils admissible in KATZ
and `Claim.allGeometricSections`. Its output gives the common open and the trivializations there. -/
def PencilOpenInRange (ι : Coeff →+* ℂ) : Prop :=
  ∀ n, 4 ≤ n → n ≤ 6 → ∃ p₀ : ℕ, ∀ b ≤ n-3,
    ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k → ∀ (_odd : ringChar k ≠ 2)
      (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
      (ψ : AddChar k ℂ) (c : ComplexWittCharacter (ι.comp (algebraMap ℚ_[2] Coeff)) ψ), ψ ≠ 1 → v ≠ 0 →
      let P := quadricCubic Q F v hq hf
      (∀ z : Alg k, P.memberGeometry z (n-3) b) → P.specializationRange (n-2+b) → PencilTwistControl P c →
      GeometricPencilOpen Q F v hq hf ι ψ b

theorem pencilChartInRange_of_open (openRows : PencilOpenInRange ι) : PencilChartVanishingInRange ι := by
  intro n lo hi
  obtain ⟨N,h⟩ := openRows n lo hi
  refine ⟨max N (quadricCubic_finiteTwistedLine_uniform n).choose,?_⟩
  intro b cap k _ _ large odd Q F v hq hf ψ c nt nv P geom range control d hd _
  have e := h b cap k ((le_max_left ..).trans_lt large) odd Q F v hq hf ψ c nt nv geom range control
  exact pencilChart_of_geometricOpen Q F v hq hf ι ψ lo cap ((le_max_right ..).trans_lt large) odd nt geom e d hd

end DimensionGrowth.Katz
