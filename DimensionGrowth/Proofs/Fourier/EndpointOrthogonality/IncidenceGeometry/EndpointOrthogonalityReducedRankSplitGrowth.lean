/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteFrameExtensions
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityMarkedConstructiblePhase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactRanks

/-! The actual compact rank cutoff on the reduced geometric mask bounds
the original scalar sums at every positive multiple of a splitting degree. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}

/-- The splitting degree and prefactor may depend on the endpoint. The
cutoff is on its original reduced compact module with its original
character, even when the reduced polynomial or mask is not defined over k. -/
theorem originalSplitGrowth_of_reducedCutoff (base : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights (base.withGeometricRanks ι)) (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (cx : ∃ b, complexity E.openSet b)
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (u : ℕ)
    (cut : ∀ i > u, Module.finrank Coeff (E.reducedScalarCompactModule h l pair cx odd ι ψ i) = 0) :
    ∃ (m : ℕ) (C : ℝ), 0 < m ∧ 0 ≤ C ∧ ∀ r > 0, ∃ (F : TopWeightExtension k),
      Module.finrank k F.carrier = m*r ∧ ‖extensionSum (E.originalScalarPhase h l pair) F.embedding ψ 0‖ ≤
        C * (residueSize k^((f:ℝ)+(u:ℝ)/2))^(m*r) := by
  classical
  let H := base.withGeometricRanks ι
  let R := E.reduced h l pair
  obtain ⟨p,A,z,desc,size,marked⟩ := geometricPolynomialPhase_markedFamily (R.domain 0)
    (E.scalarSlicePolynomial h l 0) (E.reducedDomain_constructible h l pair cx)
  have fibre : A.geometricFibre z = R := marked.trans (E.reduced_eq_scalarPolynomial h l pair).symm
  obtain ⟨m,hm,fields⟩ := exists_frameExtensions_throughParameter E z
  let T := Finset.range (2*(t+2)+1)
  let C := ∑ i ∈ T, H.rank A ψ z i
  refine ⟨m,C,hm,Nat.cast_nonneg _,fun r hr ↦ ?_⟩
  obtain ⟨F,x,e,deg,lift,compat⟩ := fields r hr
  refine ⟨F,deg,?_⟩
  have redSum : extensionSum R F.embedding ψ 0 = extensionSum A F.embedding ψ x := by
    rw [←fibre,←lift]
    rfl
  obtain ⟨roots,formula⟩ := trace k p (t+2) A ψ odd desc size nt F.carrier F.embedding x
  have card (i : ℕ) : (H.eigenvalues A ψ F.embedding x i).card = H.rank A ψ z i :=
    (roots i).1.trans (congrArg (fun w ↦ H.rank A ψ w i) lift)
  have vanish (i : ℕ) (_ : i ∈ T) (hi : u < i) : H.eigenvalues A ψ F.embedding x i = 0 := by
    apply Multiset.card_eq_zero.mp
    rw [card,geometricRanks_fibre base ι k p (t+2) A ψ z i,fibre,
      E.geometricRanks_reducedScalar h l pair cx base odd ι ψ i]
    exact cut i hi
  have one : 1 ≤ residueSize F.carrier := by
    dsimp only [residueSize]
    exact_mod_cast Fintype.card_pos (α:=F.carrier)
  have estimate : ‖extensionSum A F.embedding ψ x‖ ≤ C*residueSize F.carrier^((u:ℝ)/2) := by
    rw [formula]
    simpa only [card,C] using weightedFrobeniusTrace_bound T (H.eigenvalues A ψ F.embedding x) _
      one u vanish (fun i _ ↦ (roots i).2.1)
  have cardF : residueSize F.carrier = residueSize k ^ (m*r) := by
    unfold residueSize
    rw [←deg,Module.card_eq_pow_finrank (K:=k) (V:=F.carrier),Nat.cast_pow]
  have nonneg : 0 < residueSize k := by unfold residueSize; positivity
  rw [E.splitScalarTrace_over_extension F.embedding e compat h l pair ψ nt,redSum,norm_mul,norm_pow]
  have normCard : ‖(Fintype.card F.carrier : ℂ)‖ = residueSize F.carrier := by simp [residueSize]
  rw [normCard]
  calc
    _ ≤ residueSize F.carrier^f * (C * residueSize F.carrier ^ ((u:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left estimate (pow_nonneg (zero_le_one.trans one) _)
    _ = C * (residueSize k^((f:ℝ)+(u:ℝ)/2))^(m*r) := by
      rw [mul_left_comm,←Real.rpow_natCast (residueSize F.carrier) f,←Real.rpow_add (zero_lt_one.trans_le one),
        cardF,Real.rpow_pow_comm nonneg.le]

end DimensionGrowth.EndpointOrthogonality
