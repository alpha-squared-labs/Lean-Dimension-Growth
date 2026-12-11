/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiMixedLinePolynomial
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseClosedPoints
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateCharacters

/-! Extension-field traces of the mixed line Euler polynomial.
The coordinate contributes the norm of the point, including in proper
subfields, and the phase contributes the trace of its value. -/
@[expose] public noncomputable section
open Polynomial IntermediateField Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k : Type} [Field k] [Fintype k] (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]

omit [Fintype k] in
private theorem norm_rootProduct (x : E) (r : ℕ) (rank : (minpoly k x).natDegree*(r+1) = Module.finrank k E) :
    Algebra.norm k x = monicRootProduct ((minpoly k x)^(r+1)) := by
  let pb := adjoin.powerBasis (IsIntegral.of_finite k x)
  have eq : minpoly k pb.gen = minpoly k x := by rw [adjoin.powerBasis_gen,minpoly_gen]
  have norm : Algebra.norm k (AdjoinSimple.gen k x) = monicRootProduct (minpoly k x) := by
    rw [← adjoin.powerBasis_gen (IsIntegral.of_finite k x), Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    change (-1:k)^pb.dim * (minpoly k pb.gen).coeff 0 = _
    rw [← pb.natDegree_minpoly,eq,monicRootProduct]
  have rel : Module.finrank k⟮x⟯ E = r+1 := by
    apply Nat.eq_of_mul_eq_mul_left (minpoly.natDegree_pos (.of_finite k x))
    rw [← adjoin.finrank (IsIntegral.of_finite k x),Module.finrank_mul_finrank,adjoin.finrank (IsIntegral.of_finite k x),rank]
  rw [Algebra.norm_eq_norm_adjoin k x,norm,rel]
  simp only [monicRootProduct,natDegree_pow,← constantCoeff_apply,map_pow,pow_mul,mul_pow]
  rw [← pow_mul,← pow_mul,Nat.mul_comm (r+1)]

/-- Group rational points by minimal polynomial and count all embeddings
of a closed point dividing the extension degree. -/
private theorem closedPointCoeff_of_values (w : Polynomial k → ℂ) (value : E → ℂ)
    (eval : ∀ x : E, ∀ e, (minpoly k x).natDegree*(e+1) = Module.finrank k E →
      value x = w ((minpoly k x)^(e+1))) :
    phaseClosedPointCoeff w (Module.finrank k E) = ∑ x, value x := by
  let n := Module.finrank k E
  let S := (monicPrimePowersUpTo k n).filter (fun a ↦ a.1.natDegree*(a.2+1)=n)
  let j (x : E) := (minpoly k x,n/(minpoly k x).natDegree-1)
  have index (x : E) : (minpoly k x).natDegree*((j x).2+1)=n := by
    have div := minpoly.degree_dvd (IsIntegral.of_finite k x)
    have pos := Nat.div_pos (Nat.le_of_dvd Module.finrank_pos div) (minpoly.natDegree_pos (.of_finite k x))
    dsimp only [j,Prod.snd]
    rw [Nat.sub_add_cancel pos,Nat.mul_div_cancel' div]
  have covers (x : E) (_ : x∈univ) : j x∈S := by
    have ix := IsIntegral.of_finite k x
    exact mem_filter.mpr ⟨(mem_monicPrimePowersUpTo ..).mpr ⟨minpoly.monic ix,minpoly.irreducible ix,(index x).le⟩,index x⟩
  unfold phaseClosedPointCoeff
  rw [← sum_fiberwise_of_maps_to covers value]
  apply sum_congr rfl
  rintro ⟨P,e⟩ ha
  obtain ⟨h,deg⟩ := mem_filter.mp ha
  obtain ⟨mp,ir,_⟩ := (mem_monicPrimePowersUpTo ..).mp h
  change P.natDegree*(e+1)=n at deg
  have eq (x : E) : j x=(P,e) ↔ minpoly k x=P := by
    refine ⟨fun he ↦ congrArg Prod.fst he,fun hx ↦ Prod.ext hx ?_⟩
    have eqn := index x
    rw [hx,←deg] at eqn
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left ir.natDegree_pos eqn)
  simp only [eq]
  have point (x : E) (hx : x∈univ.filter (fun x : E ↦ minpoly k x=P)) : value x = w (P^(e+1)) := by
    have m := (mem_filter.mp hx).2
    simpa only [m] using eval x e (m ▸ deg)
  rw [sum_congr rfl point,sum_const,nsmul_eq_mul,closedPoint_card E P mp ir ⟨e+1,deg.symm⟩]

/-- Logarithmic Euler coefficients give the exponential sums over the
actual finite extensions, with the original trace and norm. -/
theorem mixedLine_closedPointTrace (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (f : Polynomial k) :
    phaseClosedPointCoeff (mixedLineWeight ψ χ f) (Module.finrank k E) =
      ∑ x : E, ψ (Algebra.trace k E (aeval x f)) * χ (Algebra.norm k x) := by
  apply closedPointCoeff_of_values
  intro x e rank
  rw [mixedLineWeight,trace_rootPhase E ψ f x e rank,norm_rootProduct E x e rank]

/-- In odd characteristic the lifted sign character is the quadratic
character on each extension, with value zero at the deleted origin. -/
theorem mixedLine_quadraticTrace [DecidableEq k] [DecidableEq E] (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (f : Polynomial k) :
    phaseClosedPointCoeff (mixedLineWeight ψ ((quadraticChar k).ringHomComp (Int.castRingHom ℂ)) f)
      (Module.finrank k E) = ∑ x : E, ψ (Algebra.trace k E (aeval x f)) * (quadraticChar E x : ℂ) := by
  rw [mixedLine_closedPointTrace]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg (_ * ·) (congrArg (Int.cast : ℤ → ℂ)
    (quadraticCharacter_norm (L := k) (M := E) odd ((Algebra.ringChar_eq k E) ▸ odd) x))

end DimensionGrowth.BettiPhaseGraph
