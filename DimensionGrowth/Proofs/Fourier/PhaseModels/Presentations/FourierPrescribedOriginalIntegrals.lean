/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalMarkedIntegral
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentSmoothOpen
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualBinaryMonodromy
import Mathlib.RingTheory.Smooth.Locus

/-! A common large-characteristic parameter cut for every specialization
of any prescribed bounded format, including its additional polynomial tests. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The arity, equation-format and parameter-locus budgets are independent.
The actual zero masks, coefficient specialization and additional tests can
all be chosen after the bounds. One principal open works for all cells. -/
theorem largePrime_uniformOriginalFormatRefinements (b F c : ℕ) :
    ∃ p₀ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ), p+n ≤ b → p₀ < ringChar k →
      ∀ (s : IntegralPatternFormat F) (θ : IntegralPatternRing (p+n+2) F s →+* Alg k)
        (S C : Set (Vec (Alg k) p)) (r : ℕ), complexity S c → affineDim S = r →
        ∀ top : topComponent S C r,
        let Q : PrimeSpectrum (Poly (Alg k) p) := ⟨vanishingIdeal (Alg k) C,top.2.1⟩
        ∃ h : Poly (Alg k) p, h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧
          complexity {z | eval z h ≠ 0} (p+(N+1)+1) ∧
          ∀ H : Poly (Alg k) p, h ∣ H → H ∉ Q.asIdeal → ∀ a ∈ s.2, integralOriginalCellPhaseLisse s a θ Q H k := by
  classical
  let I := Fin (b+1) × Fin (b+1) × ((s : IntegralPatternFormat F) × Finset (Fin s.1.val))
  let d (x : I) := (integralSignedCell_fieldUniformKummerCut x.2.2.1 x.2.2.2
    (integralSignedGraphWeightIndex x.1 x.2.1) (integralSignedGraphPhaseIndices x.1 x.2.1)
    (ZMod 2) (integralProjectedCellCompactification _ _ _ _ _)).choose
  let m := Finset.univ.sup d
  let z (x : I) := (cellStalkBound x.1 x.2.1 x.2.2.1 x.2.2.2 (integralSignedGraphPhaseIndices x.1 x.2.1)).choose
  let D := Finset.univ.sup z
  let l (x : I) := (integralCellClosedRoot_uniformCut x.1 x.2.1 x.2.2.1 x.2.2.2 m).choose
  let L := Finset.univ.sup l
  obtain ⟨T,roots⟩ := phaseBoundary_uniformReducedEtaleCut m
  let δ (t : Fin (b+1) × Fin (b+1)) := (uniform_topComponentSmoothOpen c t.1.val t.2.val).choose
  let M := Finset.univ.sup δ
  refine ⟨max 2 (max m (max D M)),2^(F*F)*(T+L)+b*M,?_⟩
  intro k _ _ p n arity large s θ S C r cx dim top Q
  let Cell := {a // a ∈ s.2}
  let ix (a : Cell) : I := (⟨p,by omega⟩,⟨n,by omega⟩,⟨s,a.val⟩)
  have fact : (m.factorial : k) ≠ 0 := by
    rw [Ne,ringChar.spec]
    exact (CharP.char_is_prime k (ringChar k)).dvd_factorial.not.mpr (by omega)
  have good : (m.factorial : Alg k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (Alg k))]
    simpa only [map_zero] using (algebraMap k (Alg k)).injective.ne fact
  have cellOpen (a : Cell) :
      ∃ cut : Poly (Alg k) p, cut ∉ Q.asIdeal ∧ cut.totalDegree ≤ T+L ∧
        ∀ h : Poly (Alg k) p, cut ∣ h → h ∉ Q.asIdeal →
          Algebra.Smooth (Alg k) (Localization.Away (Ideal.Quotient.mk Q.asIdeal h)) →
          integralOriginalCellPhaseLisse s a.val θ Q h k := by
    let x := ix a
    obtain ⟨g,live,degree,_,loc⟩ := (integralSignedCell_fieldUniformKummerCut s a.val
      (integralSignedGraphWeightIndex p n) (integralSignedGraphPhaseIndices p n)
      (ZMod 2) (integralProjectedCellCompactification p n s a.val (integralSignedGraphPhaseIndices p n))).choose_spec
      (Alg k) θ (phaseCylinderPrime Q)
    have deg : g.totalDegree ≤ m := degree.trans (Finset.le_sup (f:=d) (Finset.mem_univ x))
    obtain ⟨u,un,ud,_,same⟩ := roots (Alg k) p Q g deg live good
    obtain ⟨v,vn,vd,closed⟩ := (integralCellClosedRoot_uniformCut p n s a.val m).choose_spec (Alg k) θ Q g deg live
    have vd' := vd.trans (Finset.le_sup (f:=l) (Finset.mem_univ x))
    refine ⟨u*v,Q.isPrime.mul_notMem un vn,(totalDegree_mul u v).trans (Nat.add_le_add ud vd'),?_⟩
    intro h dv nz sm alg
    exact originalSignedCell_integral_of_markedBoundary s a.val θ Q h k g nz
      (hasReducedPhaseBoundary_of_dvd same (_root_.map_dvd _ ((dvd_mul_right u v).trans dv)))
      (integralCellClosedRootLisse_of_dvd closed ((dvd_mul_left v u).trans dv)) loc (z x)
      (cellStalkBound p n s a.val (integralSignedGraphPhaseIndices p n)).choose_spec
      ((Finset.le_sup (f:=z) (Finset.mem_univ x)).trans_lt (by omega : D < ringChar k)) (by omega)
  choose cell hLive degrees all using cellOpen
  let whole := ∏ a : Cell,cell a
  have wholeLive : whole ∉ Q.asIdeal := by
    intro bad
    obtain ⟨a,_,hit⟩ := Q.isPrime.prod_mem_iff.mp bad
    exact hLive a hit
  have count : Fintype.card Cell ≤ 2^(F*F) := by
    simpa [Cell] using (integralSignedCell_bounds s (p+n+2) ∅ (integralSignedGraphWeightIndex p n)).1
  have wholeDeg : whole.totalDegree ≤ 2^(F*F)*(T+L) := calc
    _ ≤ ∑ a : Cell,(cell a).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _a : Cell,(T+L) := Finset.sum_le_sum (fun a _ ↦ degrees a)
    _ = Fintype.card Cell*(T+L) := by simp
    _ ≤ 2^(F*F)*(T+L) := Nat.mul_le_mul_right _ count
  have dimCap := (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ _)
  rw [dim] at dimCap
  have rp : r ≤ p := by exact_mod_cast dimCap
  let t : Fin (b+1) × Fin (b+1) := (⟨p,by omega⟩,⟨r,by omega⟩)
  have le : δ t ≤ M := Finset.le_sup (f:=δ) (Finset.mem_univ t)
  have char : δ t < ringChar (Alg k) := (Algebra.ringChar_eq k (Alg k)) ▸ (by omega : δ t < ringChar k)
  obtain ⟨v,vn,vd,sm⟩ := (uniform_topComponentSmoothOpen c t.1.val t.2.val).choose_spec
    (Alg k) char S C cx dim top
  have lim := (totalDegree_mul whole v).trans (Nat.add_le_add wholeDeg
    (vd.trans (Nat.mul_le_mul (by dsimp [t]; omega : t.1.val-t.2.val ≤ b) le)))
  have nz := Q.isPrime.mul_notMem wholeLive vn
  refine ⟨whole*v,nz,lim,principalCut_complexity _ lim,fun H refineCut nzH a ha ↦ ?_⟩
  let P := Q.asIdeal
  let : Algebra.FinitePresentation (Alg k) (Poly (Alg k) p ⧸ P) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have smooth : Algebra.Smooth (Alg k) (Localization.Away (Ideal.Quotient.mk Q.asIdeal H)) := by
    obtain ⟨w,eq⟩ := ((dvd_mul_left v whole).trans refineCut)
    rw [eq,map_mul]
    exact Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp
      (Set.Subset.trans (PrimeSpectrum.basicOpen_mul_le_left ..) (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr sm))
  intro alg
  exact all ⟨a,ha⟩ _ (((Finset.dvd_prod_of_mem cell (Finset.mem_univ _)).trans (dvd_mul_right whole v)).trans refineCut) nzH smooth

/-- Lissity on the selected bounded open itself for the prescribed format. -/
theorem largePrime_uniformOriginalFormat (b F c : ℕ) :
    ∃ p₀ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ), p+n ≤ b → p₀ < ringChar k →
      ∀ (s : IntegralPatternFormat F) (θ : IntegralPatternRing (p+n+2) F s →+* Alg k)
        (S C : Set (Vec (Alg k) p)) (r : ℕ), complexity S c → affineDim S = r →
        ∀ top : topComponent S C r,
        let Q : PrimeSpectrum (Poly (Alg k) p) := ⟨vanishingIdeal (Alg k) C,top.2.1⟩
        ∃ h : Poly (Alg k) p, h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧
          complexity {z | eval z h ≠ 0} (p+(N+1)+1) ∧ ∀ a ∈ s.2, integralOriginalCellPhaseLisse s a θ Q h k := by
  obtain ⟨p₀,N,good⟩ := largePrime_uniformOriginalFormatRefinements b F c
  refine ⟨p₀,N,fun k _ _ p n arity large s θ S C r cx dim top ↦ ?_⟩
  obtain ⟨h,nz,deg,ct,localOn⟩ := good k p n arity large s θ S C r cx dim top
  exact ⟨h,nz,deg,ct,localOn h dvd_rfl nz⟩

end DimensionGrowth.Fourier
