/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedRootCellLisse
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualBinaryTameness

/-! The dense parameter open for the tame punctured line and the
finite étale omitted roots also handles the original compact sheaves
on those roots, in every cohomological degree. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A root model over a dense parameter chart base changes to any
smaller principal chart. Both divisibilities survive. -/
theorem hasReducedPhaseBoundary_of_dvd {R : Type} [CommRing R] {a b : R} {g : Polynomial R}
    (good : hasReducedPhaseBoundary g a) (divides : a ∣ b) : hasReducedPhaseBoundary g b := by
  let η := algebraMap R (Localization.Away b)
  have au := isUnit_of_dvd_unit (_root_.map_dvd η divides) (IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away b) b)
  let ψ : Localization.Away a →+* Localization.Away b := IsLocalization.Away.lift a au
  have comp : ψ.comp (algebraMap R _) = η := IsLocalization.Away.lift_comp ..
  have eq : (g.map (algebraMap R _)).map ψ = g.map η := by rw [Polynomial.map_map,comp]
  obtain ⟨q,mon,sep,d,n,pow⟩ := good
  exact ⟨q.map ψ,mon.map ψ,sep.map,eq ▸ Polynomial.map_dvd ψ d,n,by
    simpa only [eq,Polynomial.map_pow] using Polynomial.map_dvd ψ pow⟩

theorem integralCellClosedRootLisse_of_dvd {b p n : ℕ} {s : IntegralPatternFormat b}
    {a : Finset (Fin s.1.val)} {K : Type} [Field K] {θ : IntegralPatternRing (p+n+2) b s →+* K}
    {Q : PrimeSpectrum (Poly K p)} {g : Poly K (p+1)} {h d : Poly K p}
    (loc : integralCellClosedRootLisse p n s a θ Q g h) (divides : h ∣ d) :
    integralCellClosedRootLisse p n s a θ Q g d := by
  intro A _ ψ zero unit
  let η := (ψ.comp Polynomial.C).comp (Ideal.Quotient.mk Q.asIdeal)
  exact loc A ψ zero (isUnit_of_dvd_unit (_root_.map_dvd η divides) unit)

/-- For any fixed degree budget on the omitted phase equation, a single
bounded parameter cut gives lissity on the closed roots of every cell. -/
theorem uniformClosedCellCuts (b m : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p n : ℕ),p+n ≤ b → ∀ (s : IntegralPatternFormat (signedGraphFormatBudget b))
      (θ : IntegralPatternRing (p+n+2) _ s →+* K) (Q : PrimeSpectrum (Poly K p)) (d : Poly K (p+1)),
      d.totalDegree ≤ m → d ∉ (phaseCylinderPrime Q).asIdeal → ∃ h : Poly K p,
        h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧ ∀ a ∈ s.2,integralCellClosedRootLisse p n s a θ Q d h := by
  classical
  let C := signedGraphFormatBudget b
  let I := Fin (b+1) × Fin (b+1) × ((s : IntegralPatternFormat C) × Finset (Fin s.1.val))
  choose M cuts using fun q : I ↦ integralCellClosedRoot_uniformCut q.1 q.2.1 q.2.2.1 q.2.2.2 m
  let N := Finset.univ.sup M
  refine ⟨2^(C*C)*N,fun K _ p n dim s θ Q d deg live ↦ ?_⟩
  let Cell := {a // a ∈ s.2}
  let index (a : Cell) : I := (⟨p,by omega⟩,⟨n,by omega⟩,⟨s,a.val⟩)
  choose h hn hd loc using fun a : Cell ↦ cuts (index a) K θ Q d deg live
  let test (a : Cell) : Poly K p := h a
  let whole : Poly K p := ∏ a : Cell,test a
  have count : Fintype.card Cell ≤ 2^(C*C) := by
    simpa [Cell,C] using (integralSignedCell_bounds s (p+n+2) ∅ (integralSignedGraphWeightIndex p n)).1
  have degree : whole.totalDegree ≤ 2^(C*C)*N := calc
    _ ≤ ∑ a : Cell,(h a : Poly K p).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _a : Cell,N := Finset.sum_le_sum (fun a _ ↦ (hd a).trans (Finset.le_sup (f:=M) (Finset.mem_univ (index a))))
    _ = Fintype.card Cell*N := by simp
    _ ≤ 2^(C*C)*N := Nat.mul_le_mul_right _ count
  refine ⟨whole,fun bad ↦ ?_,degree,fun a ha ↦ integralCellClosedRootLisse_of_dvd (loc ⟨a,ha⟩)
    (Finset.dvd_prod_of_mem test (Finset.mem_univ (⟨a,ha⟩ : Cell)))⟩
  obtain ⟨a,_,bad⟩ := Q.isPrime.prod_mem_iff.mp bad
  exact hn a bad

/-- In sufficiently large residue characteristic a single bounded dense
parameter cut gives a finite étale same-root divisor and, for every cell,
tame projected binary cohomology on each geometric punctured curve and
locally constant projected binary compact cohomology on the divisor. -/
theorem boundedPhase_uniformClosedRootBoundary (b : ℕ) :
    ∃ M N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b → M < ringChar k →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ Q : PrimeSpectrum (Poly (Alg k) p), ∃ (h : Poly (Alg k) p) (d : Poly (Alg k) (p+1)),
          h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧ complexity {z | eval z h ≠ 0} (p+(N+1)+1) ∧
          d ∉ (phaseCylinderPrime Q).asIdeal ∧ d.totalDegree ≤ M ∧
          hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (Ideal.Quotient.mk Q.asIdeal h) ∧
          ∀ a ∈ s.2,integralPhaseProjectionTameOn p n s a θ (phaseCylinderPrime Q) d ∧
            integralCellClosedRootLisse p n s a θ Q d h := by
  obtain ⟨M,N,openCut⟩ := boundedPhase_uniformResidualTameBoundary b
  obtain ⟨C,closedCut⟩ := uniformClosedCellCuts b M
  refine ⟨M,N+C,fun k _ _ p n A size large ↦ ?_⟩
  obtain ⟨s,θ,parts,on⟩ := openCut k p n A size large
  refine ⟨s,θ,parts,fun Q ↦ ?_⟩
  obtain ⟨u,d,un,ud,_,live,deg,reduced,tame⟩ := on Q
  obtain ⟨v,vn,vd,closed⟩ := closedCut (Alg k) p n (by have := size.1.1; omega) s θ Q d deg live
  have lim := (totalDegree_mul u v).trans (Nat.add_le_add ud vd)
  refine ⟨u*v,d,Q.isPrime.mul_notMem un vn,lim,principalCut_complexity _ lim,live,deg,
    hasReducedPhaseBoundary_of_dvd reduced (_root_.map_dvd _ (dvd_mul_right u v)),fun a ha ↦ ?_⟩
  exact ⟨tame a ha,integralCellClosedRootLisse_of_dvd (closed a ha) (dvd_mul_left v u)⟩

end DimensionGrowth.Fourier
