/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricPhase
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The polynomial phase and its geometric Artin–Schreier test on the
actual fibres and frequencies of `Claim.topDegreeTwists` and `Claim.fourierSupport`. -/

@[expose] public noncomputable section
open scoped Classical
open Module MvPolynomial
namespace DimensionGrowth

namespace Twists

variable {k : Type} [Field k] {r n m : ℕ} (T : Twists k r n m)

/-- Freeze the base point and the original frequency, keeping precisely
the polynomial whose additive character enters the stalk. -/
def phasePolynomial (z : Vec (Alg k) r) (w : Vec (Alg k) m) : Poly (Alg k) n :=
  let freeze := aeval (Fin.append (MvPolynomial.C ∘ z) (X : Fin n → Poly (Alg k) n))
  freeze (geometric T.phase) + ∑ i, MvPolynomial.C (w i) * freeze (geometric (T.outputs i))

theorem phasePolynomial_eval (z : Vec (Alg k) r) (w : Vec (Alg k) m) (x : Vec (Alg k) n) :
    eval x (T.phasePolynomial z w) = eval (Fin.append z x) (geometric T.phase) + dot w (T.D z x) := by
  let g := Fin.append (MvPolynomial.C ∘ z) (X : Fin n → Poly (Alg k) n)
  have value (P : Poly (Alg k) (r+n)) : eval x (aeval g P) = eval (Fin.append z x) P := by
    change aeval (R:=Alg k) x (aeval g P) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    congr 2
    funext i
    cases i using Fin.addCases <;> simp [g]
  change eval x (aeval g (geometric T.phase) + ∑ i, MvPolynomial.C (w i) * aeval g (geometric (T.outputs i))) = _
  simp only [map_add,map_sum,map_mul,eval_C,value,D,dot]

theorem phasePolynomial_degree {b : ℕ} (size : T.size b)
    (z : Vec (Alg k) r) (w : Vec (Alg k) m) : (T.phasePolynomial z w).totalDegree ≤ b := by
  let g := Fin.append (MvPolynomial.C ∘ z) (X : Fin n → Poly (Alg k) n)
  have deg (P : Poly k (r+n)) :
      (aeval g (geometric P)).totalDegree ≤ P.totalDegree := by
    have bound := totalDegree_aeval_le (D:=1) (geometric P) (f:=g)
      (fun i _ ↦ by cases i using Fin.addCases <;> simp [g])
    exact (bound.trans_eq (mul_one _)).trans (Finset.sup_mono (support_map_subset _ _))
  apply (totalDegree_add ..).trans (max_le ((deg _).trans size.1) _)
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simpa using (deg _).trans (size.2.1 i))

end Twists

/-- The generic Artin–Schreier sheaf is still nontrivial on every
component of a cover of degree at most two. In particular this includes
the two possible degrees of the cover trivializing a quadratic Kummer unit. -/
def QuadraticCoverPhaseIrreducible {k : Type} [Field k] {n : ℕ}
    (p : ℕ) (C : Set (Vec k n)) (P : Poly k n) : Prop :=
  let A : Type := Poly k n ⧸ vanishingIdeal k C
  ∀ (F E : Type) [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
    [IsFractionRing A F] [Field E] [Algebra F E] [FiniteDimensional F E],
    finrank F E ≤ 2 → ∀ (u c : k), u ≠ 0 → Irreducible
      ((Polynomial.X : Polynomial E) ^ p - Polynomial.X - Polynomial.C
        (algebraMap F E (algebraMap k F u * algebraMap A F (Ideal.Quotient.mk (vanishingIdeal k C) P)
          + algebraMap k F c)))

/-- One threshold for all numbers of parameters, variables and outputs.
Only the original size budget is fixed. The generic cover remains
irreducible for every nonzero scalar giving an additive character and
after any quadratic Kummer cover, in the original frequency coordinates. -/
theorem fourierPhase_uniformTwists (b : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (r n m : ℕ) (T : Twists k r n m), T.size b → ∀ z w (e : ℕ) C,
    affineDim (T.domain z) = e → topComponent (T.domain z) C e →
    w ∉ constantPhaseFrequencies (fun x ↦ eval (Fin.append z x) (geometric T.phase)) (T.D z) C →
    QuadraticCoverPhaseIrreducible (ringChar k) C (T.phasePolynomial z w) := by
  choose cutoff admitPhase using fun n e ↦ fourierPhase_uniformGeometricComponent n e b b
  let dims := Finset.range (b+1)
  let threshold := dims.sup (fun n ↦ dims.sup (cutoff n))
  refine ⟨max 2 threshold,?_⟩
  intro k _ _ large r n m T size z w e C dim top different
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : CharP (Alg k) p := (Algebra.charP_iff k (Alg k) p).mp (ringChar.charP k)
  have input := size.2.2.2.1.1
  have bound : (r+m)+n ≤ b := input.1
  have ambient := (affineDim_mono (Set.subset_univ (T.domain z))).trans_eq (affineDim_univ n)
  rw [dim] at ambient
  have en : e ≤ n := by exact_mod_cast ambient
  have eSmall : e ∈ dims := Finset.mem_range.mpr (by omega)
  have nSmall : n ∈ dims := Finset.mem_range.mpr (by omega)
  have small : cutoff n e < p := ((Finset.le_sup (f:=cutoff n) eSmall).trans
    (Finset.le_sup (f:=fun n ↦ dims.sup (cutoff n)) nSmall)).trans_lt ((le_max_right 2 threshold).trans_lt large)
  have fibre : complexity (T.domain z) b := by
    have sliced := complexity.fibre input (Fin.append z (0:Vec (Alg k) m))
    have eq : {x : Vec (Alg k) n | Fin.append (Fin.append z (0 : Vec (Alg k) m)) x ∈ joint T.family.domain}
        = T.domain z := by
      ext x
      change (fun j ↦ Fin.append (Fin.append z (0:Vec (Alg k) m)) x (j.natAdd (r+m))) ∈
        T.domain (fun j ↦ Fin.append (Fin.append z (0:Vec (Alg k) m)) x ((j.castAdd m).castAdd n)) ↔ _
      simp only [Fin.append_right,Fin.append_left]
    exact eq ▸ sliced
  have diff : ∃ x ∈ C, ∃ y ∈ C, eval x (T.phasePolynomial z w) ≠ eval y (T.phasePolynomial z w) := by
    by_contra! equal
    exact different (fun x hx y hy ↦ by simpa only [Twists.phasePolynomial_eval] using equal x hx y hy)
  have irrational := admitPhase n e (Alg k) p small (T.domain z) C (T.phasePolynomial z w)
    fibre dim top (T.phasePolynomial_degree size z w) diff
  intro F E _ _ _ _ _ _ _ _ degree u c nz
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (Alg k) F).injective p
  exact fourierPhase_primeToDegree (irrational F u c nz)
    (Nat.not_dvd_of_pos_of_lt Module.finrank_pos (degree.trans_lt ((le_max_left 2 threshold).trans_lt large)))

/-- The remaining geometric comparison. A nonzero top stalk must be seen
on a component where the additive local system becomes generically trivial
after the cover of degree at most two trivializing its Kummer factor.
This is the assertion supplied by excision and duality on the smooth opens. -/
def TopStalkGenericCoverInput (H : EtaleData) (twisted : Bool) : Prop :=
  ∀ b : ℕ, ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (r n m : ℕ) (T : Twists k r n m) (ψ : AddChar k ℂ), ψ ≠ 1 → T.size b →
    (twisted = false → T.unit = 1) → T.finiteFibres → ∀ z (e : ℕ), affineDim (T.domain z) = e →
    ∀ w, H.rank T.family ψ (Fin.append z w) (2*e) ≠ 0 → ∃ C, topComponent (T.domain z) C e ∧
      ¬QuadraticCoverPhaseIrreducible (ringChar k) C (T.phasePolynomial z w)

/-- Uniform geometric nontriviality proves the full constant-phase
component test once the cohomological generic-point comparison is supplied. -/
theorem fourierTopPhase_of_genericCover (H : EtaleData) (twisted : Bool)
    (stalk : TopStalkGenericCoverInput H twisted) : TopPhaseComponentInput H twisted := by
  intro b
  obtain ⟨q,compare⟩ := stalk b
  obtain ⟨p,exclude⟩ := fourierPhase_uniformTwists b
  refine ⟨max p q,?_⟩
  intro k _ _ large r n m T ψ character size unit finite z e dim w nonzero
  obtain ⟨C,top,trivial⟩ := compare k ((le_max_right p q).trans_lt large) r n m T ψ
    character size unit finite z e dim w nonzero
  exact ⟨C,top,of_not_not fun different ↦ trivial (exclude k ((le_max_left p q).trans_lt large)
    r n m T size z w e C dim top different)⟩

/-- The full original-frequency `Claim.fourierSupport` conclusion, including its quadratic
twist variant, conditional on the Fourier theorem and the top-stalk
comparison on the same geometric realization. -/
theorem fourierSupport_of_genericCover (H : EtaleData) (twisted : Bool)
    (fourier : Claim.perverseFourierInput H) (stalk : TopStalkGenericCoverInput H twisted) :
    supportStatement H twisted :=
  fourierSupport_of_topPhaseComponents H twisted fourier (fourierTopPhase_of_genericCover H twisted stalk)

end DimensionGrowth
