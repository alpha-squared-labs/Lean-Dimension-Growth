/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOpenAssembly
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformSelectedGraphOpens
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierLisseStratification

/-! A fixed signed phase over an odd finite field has bounded total
compact rank as its geometric parameter ranges over the affine space. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open DimensionGrowth.Fourier DimensionGrowth.Fourier.FiniteParameterChart EllipticArtinSchreier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- All finite characteristics allowed by the signed phase are included.
The bound here may depend on the phase, field and character. -/
theorem geometricSeed_parameterRankBound (seed : EtaleData) (ι : Coeff →+* ℂ)
    {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (size : A.bounded b) (nt : ψ ≠ 1) :
    ∃ B : ℕ, ∀ z, ∑ j ∈ Finset.range (2*n+1),
      ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ z j ≤ B := by
  classical
  let mass (z : Vec (Alg k) p) := ∑ j ∈ Finset.range (2*n+1),
    ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ z j
  let P (U : Set (Vec (Alg k) p)) := ∀ x ∈ U, ∀ y ∈ U, mass x = mass y
  choose M opens using uniformSelectedGraphOpens ι b
  choose H components using fun c ↦ uniformParameterComponentComplexity c p
  let budget (c : ℕ) := H c + (p+(M c+1)+1) + H c*(p+(M c+1)+1)
  obtain ⟨_,cover⟩ := quantitativeCoverWithin p (p+1) (p+1) budget
  let T : Set (Vec (Alg k) p) := Set.univ
  let chart : Chart (Alg k) p := ⟨[],[]⟩
  have cx : complexity T (p+1) := by
    have eq : chart.carrier = T := by ext; simp [chart,Chart.carrier,T]
    simpa only [eq,Nat.add_zero] using Chart.complexity_carrier (show chart.bounded 0 by simp [chart,Chart.bounded])
  have cap : dimAtMost T ((p+1 : ℕ)-1 : ℤ) := by
    simpa [T] using dimAtMost_of_affineDim_le _ (affineDim_univ (k:=Alg k) p).le
  obtain ⟨L,_,covers,pieces⟩ := cover (Alg k) T P (by
    intro c r S _ cs dim C top
    let I := vanishingIdeal (Alg k) C
    have : I.IsPrime := top.2.1
    have closedC : zeroLocus (Alg k) I = C := top.1
    obtain ⟨g,nz,deg,selected⟩ := opens c k p n A ψ odd size nt S C r cs dim top
    have cc := components c (Alg k) S C r cs dim top
    refine ⟨points I g,points_complexity I g (closedC.symm ▸ cc) deg,?_,?_⟩
    · intro x hx y hy
      exact Finset.sum_congr rfl fun j _ ↦
        ConstructibleSignedCompactLissity.constantRanks ι ψ (selected j) seed ⟨x,hx⟩ ⟨y,hy⟩
    · simpa only [closedC] using points_dimension I g (closedC.symm ▸ top.2.2.1) nz
    ) T (Set.Subset.rfl) cx cap
  let value (W : Set (Vec (Alg k) p)) := if h : W.Nonempty then mass h.choose else 0
  refine ⟨L.toFinset.sup value,fun z ↦ ?_⟩
  obtain ⟨W,mem,hz⟩ := covers z (Set.mem_univ z)
  have h : W.Nonempty := ⟨z,hz⟩
  have eq : mass z = value W := by
    simp only [value,dite_eq_left h]
    exact (pieces W mem).2 z hz _ h.choose_spec
  exact eq.le.trans (Finset.le_sup (f:=value) (List.mem_toFinset.mpr mem))

end DimensionGrowth
