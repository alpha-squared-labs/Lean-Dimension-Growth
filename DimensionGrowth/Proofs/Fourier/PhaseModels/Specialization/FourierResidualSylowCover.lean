/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualGaloisTame
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.PrimeToEllFiltration

/-! The odd-degree cover of the binary local system is an intermediate
object of its actual monodromy kernel cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U : Scheme.{0}} [ConnectedSpace U] (x : GeometricPoint U)
  (F : EtaleModules.{0,0} (ZMod 2) U) (loc : zmodFiniteTypeLocallyConstant 2 U F)
local notation "Γ₀" => EtaleFundamentalGroup U x
local notation "rep" => residualBinaryCover F loc
local notation "pointAction" => residualBinaryPointAction F loc x
local notation "fib" => finiteEtaleFiberFunctor x
local notation "site" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "base" => (site).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))

/-- The Sylow intermediate has odd degree dividing the factorial of the
original stalk cardinality. Its pullback has an actual flag of sheaves with
constant binary factors. Its point stabilizer contains the monodromy kernel. -/
theorem residualBinary_exists_boundedSylowCover :
    ∃ (T : FiniteEtaleOver U) (t : (fib).obj T) (d : ℕ),
      ConnectedSpace T.left ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank T.hom d ∧
      ¬ 2 ∣ d ∧ d ∣ (Nat.card (binaryCompactStalk x F)).factorial ∧
      ((pointAction).ker ≤ MulAction.stabilizer (Γ₀) t) ∧
      ∃ Z : RelSeries (ConstantRankOneStep.{0} 2 ((smallEtalePullbackZMod.{0} 2 T.hom).obj F)),
        IsZero (Subobject.underlying.obj Z.head) ∧ IsIso Z.last.arrow := by
  classical
  have : Finite ((fib).obj (rep)) := finite_finiteEtaleFiber x (rep)
  let ρ := pointAction
  let H : Sylow 2 ρ.range := Classical.arbitrary _
  let A := (H : Subgroup ρ.range).comap ρ.rangeRestrict
  have inc : ρ.ker ≤ A := fun g hg ↦ by
    have hg' : ρ.rangeRestrict g = 1 := Subtype.ext hg
    change ρ.rangeRestrict g ∈ (H : Subgroup ρ.range)
    rw [hg']
    exact Subgroup.one_mem _
  let V : OpenSubgroup (Γ₀) := ⟨A,Subgroup.isOpen_mono inc (isOpen_ker_toPermHom_finiteEtaleFiber x (rep))⟩
  obtain ⟨T,φ,equiv⟩ := exists_finiteEtaleOver_quotient_fiber_equiv x V
  let t := φ.symm (QuotientGroup.mk (s := A) (1 : Γ₀))
  have φt : φ t = QuotientGroup.mk (s := A) (1 : Γ₀) := φ.apply_symm_apply _
  have stab (g : Γ₀) : g • t = t ↔ g ∈ A := by
    rw [←φ.injective.eq_iff,equiv,φt]
    change (QuotientGroup.mk (s := A) (g * 1) = QuotientGroup.mk 1) ↔ _
    rw [mul_one,QuotientGroup.eq]
    simp
  have orbit (b : (fib).obj T) : ∃ g : Γ₀, g • t = b := by
    obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (φ b)
    refine ⟨a,φ.injective ?_⟩
    rw [equiv,φt,←ha]
    change QuotientGroup.mk (s := A) (a * 1) = _
    rw [mul_one]
  have : ConnectedSpace T.left := connectedSpace_left_of_exists_smul_eq orbit
  let d := Nat.card ((fib).obj T)
  have size : d = (H : Subgroup ρ.range).index := (Nat.card_congr φ).trans
    (Subgroup.index_comap_of_surjective _ ρ.rangeRestrict_surjective)
  have dvd : d ∣ (Nat.card (binaryCompactStalk x F)).factorial := by
    rw [size,Nat.card_congr (residualBinaryCoverStalk F loc x),←Nat.card_perm]
    exact (H : Subgroup ρ.range).index_dvd_card.trans ρ.range.card_subgroup_dvd_card
  refine ⟨T,t,d,‹ConnectedSpace T.left›,isFiniteLocallyFreeOfRank_natCard_finiteEtaleFiber x T,
    size ▸ H.not_dvd_index,dvd,fun g hg ↦ (stab g).mpr (inc hg),?_⟩
  · have : ConnectedSpace (base).obj := inferInstanceAs (ConnectedSpace U)
    refine exists_relSeries_constantRankOneStep_of_fiberStabilizer Nat.prime_two (base) F loc T x t ?_
    intro _ g hg
    obtain ⟨i,hi⟩ := H.isPGroup ⟨ρ.rangeRestrict g,(stab g).mp hg⟩
    refine ⟨i, fun q ↦ ?_⟩
    have eq : ρ.rangeRestrict (g^(2^i)) = 1 := by
      rw [map_pow]
      exact congrArg Subtype.val hi
    exact congrArg (fun a : Equiv.Perm _ ↦ a q) (congrArg Subtype.val eq : ρ (g^(2^i)) = 1)

end DimensionGrowth.Fourier
