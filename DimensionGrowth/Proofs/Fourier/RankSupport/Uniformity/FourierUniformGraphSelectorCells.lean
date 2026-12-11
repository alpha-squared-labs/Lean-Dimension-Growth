/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentSelectorCoordinates
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierSelectorTestFormat
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformOriginalOrderCells

/-! A common bounded cut for the exact fibre selectors of a bounded phase
and every full mask of their defining polynomials in original coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph Deligne EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

theorem jointSignedGraph_fibre {k : Type} [Field k] {p n : ℕ} (A : Phase k p n) (z : Vec (Alg k) p) :
    {x : Vec (Alg k) (n+2) | Fin.append z x ∈ jointSignedGraph A} =
      graph (A.domain z) (A.value z) (A.unit z) := by
  ext x
  let y := Fin.append z x
  have left : front (m:=p) (n:=n) (front (n:=2) y) = z := by
    funext i
    exact Fin.append_left z x i
  have mid : back (m:=p) (n:=n) (front (n:=2) y) = front x := by
    funext i
    exact Fin.append_right z x (i.castAdd 2)
  have right : back (m:=p+n) (n:=2) y = back (m:=n) x := by
    funext i
    have eq : i.natAdd (p+n) = (i.natAdd n).natAdd p := by apply Fin.ext; simp [Nat.add_assoc]
    change y (i.natAdd (p+n)) = x (i.natAdd n)
    rw [eq]
    exact Fin.append_right z x _
  change (back (m:=p) (n:=n) (front (n:=2) y) ∈ A.domain (front (m:=p) (n:=n) (front (n:=2) y)) ∧
    back (m:=p+n) y = ![A.value _ _, A.unit _ _]) ↔ _
  rw [left,mid,right]
  rfl

variable {k : Type} [Field k] {p n F : ℕ}
local notation "Ω" => Alg k
local notation "sp" φ:arg => componentSelectorFibreMap (n+2) φ

/-- The mask equations decide all relative tests on the whole component
scheme; specialization on the principal open recovers the original graph tree. -/
def ComponentGraphSelector (A : Phase k p n) (s : IntegralPatternFormat F)
    (θ : IntegralPatternRing (p+n+2) F s →+* Ω) (Q : PrimeSpectrum (Poly Ω p))
    (D : Poly Ω p) (T : OpenClosedCut (Spec (.of (Poly (Poly Ω p ⧸ Q.asIdeal) (n+2))))) : Prop :=
  (∀ O ∈ T.opens, ∃ h : Finset (Fin s.1.val), ∀ x : PrimeSpectrum (Poly (Poly Ω p ⧸ Q.asIdeal) (n+2)),
    x ∉ O ↔ ∀ i ∈ h, MvPolynomial.map (Ideal.Quotient.mk Q.asIdeal) (jointAsFibre Ω p (n+2)
      (MvPolynomial.map θ (integralPatternTest s (p+n+2) i))) ∈ x.asIdeal) ∧
  ∀ (z : Vec Ω p) (ρ : (Poly Ω p ⧸ Q.asIdeal) →+* Ω), ρ.comp (Ideal.Quotient.mk Q.asIdeal) = eval z →
    eval z D ≠ 0 → T.pull (sp ρ) = canonicalSupportCut Ω (graph (A.domain z) (A.value z) (A.unit z)) ((n+2)+1)

/-- The complexity and principal degree bounds precede the field,
character and phase. The same tree, complete test format and common cut
work for every positive precision, cohomological degree and further cut. -/
theorem uniformGraphSelectorCells (ι : Coeff →+* ℂ) (b c : ℕ) :
    ∃ F N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b →
      ringChar k ≠ 2 → ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ (S C : Set (Vec (Alg k) p)) (r : ℕ),
        complexity S c → affineDim S = r → ∀ top : topComponent S C r,
        let Q : PrimeSpectrum (Poly (Alg k) p) := ⟨vanishingIdeal (Alg k) C,top.2.1⟩
        ∃ (s : IntegralPatternFormat F) (θ : IntegralPatternRing (p+n+2) F s →+* Alg k)
          (D : Poly (Alg k) p) (T : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2))))),
          D ∉ Q.asIdeal ∧ D.totalDegree ≤ N ∧ s.2 = Finset.univ ∧ ComponentGraphSelector A s θ Q D T ∧
          ∀ H : Poly (Alg k) p, D ∣ H → H ∉ Q.asIdeal → ∀ a, originalParameterCellOrderData s a θ Q H ι ψ := by
  classical
  let I := Fin (b+1) × Fin (b+1) × IntegralPatternFormat (signedGraphFormatBudget b)
  let budget (j : I) := (integralPattern_componentSelector j.1.val (j.2.1.val+2) j.2.2 ((j.2.1.val+2)+1)).choose
  let B := Finset.univ.sup budget
  obtain ⟨M,all⟩ := uniformOriginalOrderCells ι b (B+1) c
  refine ⟨B+1,B+M,?_⟩
  intro k _ _ p n A size odd ψ nt S C r cs dim top Q
  obtain ⟨t,φ,support⟩ := complexity_eq_integralPatternFibre (boundedPhase_jointSignedGraph_complexity A size)
  have ar := size.1.1
  let j : I := (⟨p,by omega⟩,⟨n,by omega⟩,t)
  have cap : budget j ≤ B := Finset.le_sup (Finset.mem_univ j)
  obtain ⟨g,rows,T,live,deg,num,small,tests,fibre⟩ :=
    (integralPattern_componentSelector p (n+2) t ((n+2)+1)).choose_spec (Alg k) φ Q
  obtain ⟨s,θ,masks,e,read⟩ := integralFormat_of_polynomialTests rows (num.trans cap) (fun u h ↦ (small u h).trans cap)
  have readRow (i : Fin s.1.val) : MvPolynomial.map θ (integralPatternTest s (p+n+2) i) = (e i).val := read i
  obtain ⟨d,nd,bd,_,cell⟩ := all k p n ar odd s θ ψ nt S C r cs dim top
  refine ⟨s,θ,g*d,T,Q.isPrime.mul_notMem live nd,(totalDegree_mul ..).trans (Nat.add_le_add (deg.trans cap) bd),
    masks,⟨?_,?_⟩,fun H divides nz a ↦ cell H ((dvd_mul_left d g).trans divides) nz a (masks ▸ Finset.mem_univ a)⟩
  · intro O ho
    obtain ⟨u,sub,cond⟩ := tests O ho
    refine ⟨Finset.univ.filter (fun i ↦ (e i).val ∈ u),fun x ↦ ?_⟩
    rw [cond]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    let hit (f : Poly (Alg k) (p+n+2)) := MvPolynomial.map (Ideal.Quotient.mk Q.asIdeal)
      (jointAsFibre (Alg k) p (n+2) f) ∈ x.asIdeal
    constructor
    · intro h i hi
      exact (congrArg hit (readRow i)).mpr (h _ hi)
    · intro h a ha
      obtain ⟨i,hi⟩ := e.surjective ⟨a,sub ha⟩
      have yes := h i (show (e i).val ∈ u by simpa only [hi] using ha)
      exact (congrArg hit ((readRow i).trans (congrArg Subtype.val hi))).mp yes
  · intro z ρ coords nz
    have n₀ : eval z g ≠ 0 := left_ne_zero_of_mul (by simpa only [map_mul] using nz)
    rw [fibre z ρ coords n₀,←support,jointSignedGraph_fibre]
end DimensionGrowth.Fourier
