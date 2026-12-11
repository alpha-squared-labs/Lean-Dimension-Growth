/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeFactorPair
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRows

/-! Regular centres at nonzero output have at most two compatible normal
points. At zero output the ratios are unique per first scalar, with the
odd-character bound on the compatible plane. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor

private theorem rankThree_factor_thin_pair {k : Type} [Field k] [Fintype k]
    (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=3)
    (B : Fin 6 → Poly k 3) (c : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B c x t)
    (l : Dual k (Vec k 3)) (L : Vec k 6 →ₗ[k] Vec k 3) (nl : l≠0)
    (kill : ∀ x,L (M *ᵥ x)=0) (out : ∀ t,L (quadricZeroCentreOutputs B t)=l t • t)
    (d v : Vec k 6) (p w : Vec k 3) (b r : k) (small : ¬spike L v l p b r)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0}
    let h := Fin.append d p
    let η := Fin.append v w
    ‖phaseSum ψ {x | appendMask {x | back (m:=6) x∈O} h x ∧
        (b*r*(b+r)≠0 ∧ quadricCentreCoefficient (back (m:=6) x) p b r≠0)}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot η x)‖≤2*residueSize k^(9/2:ℝ) := by
  intro O h η
  let good (t : Vec k 3) (a s : k) := a*s*(a+s)≠0 ∧ quadricCentreCoefficient t p a s≠0
  let S := Finset.univ.filter (fun t : Vec k 3 ↦ t∈O ∧ t+p∈O ∧ b*r*(b+r)≠0 ∧
    quadricCentreCoefficient t p b r≠0 ∧ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range)
  let f (t : Vec k 3) := if t∈O ∧ t+p∈O ∧ good t b r then
    ∑ x : Vec k 6,ψ (quadricCentrePhase M B c d v t p w b r x) else 0
  have card := slice_card M B L l nl kill out O (fun _ on ↦ on.2) d v p b r
  dsimp only at card
  rw [ite_eq_right small,add_zero] at card
  have cap : S.card≤2 := by
    refine (Finset.card_le_card ?_).trans card
    intro t mem
    simpa only [S,Finset.mem_filter] using mem
  let q := residueSize k
  have pos : 0≤q := Nat.cast_nonneg _
  have estimate (t : Vec k 3) : ‖f t‖ ≤ (if t∈S then q^(9/2:ℝ) else 0) := by
    by_cases on : t∈O ∧ t+p∈O ∧ good t b r
    · obtain ⟨away,bound⟩ := quadricRegularCentre_tangentSum ψ nt odd M sym B c d v t p w b r on.2.2.2
      by_cases hit : quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
      · have value := bound hit
        rw [rank] at value
        norm_num at value
        have h : t∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,on.1,on.2.1,on.2.2.1,on.2.2.2,hit⟩
        simpa only [f,ite_eq_left on,ite_eq_left h] using value.le
      · have h : t∉S := fun mem ↦ hit (Finset.mem_filter.mp mem).2.2.2.2.2
        rw [show f t=_ from ite_eq_left on,away hit,ite_eq_right h,norm_zero]
    · have h : t∉S := fun mem ↦ by
        obtain ⟨_,a,b,c,d,_⟩ := Finset.mem_filter.mp mem
        exact on ⟨a,b,c,d⟩
      rw [show f t=0 from ite_eq_right on,ite_eq_right h,norm_zero]
  rw [quadricCentre_phaseSum_fibres F M B c model O good ψ d v p w b r]
  suffices fitted : ‖∑ t,f t‖≤2*q^(9/2:ℝ) by
    refine (Eq.le ?_).trans fitted
    apply congrArg norm
    apply Finset.sum_congr rfl
    intro t _
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  calc
    _ ≤ ∑ t,if t∈S then q^(9/2:ℝ) else 0 := (norm_sum_le ..).trans (Finset.sum_le_sum (fun t _ ↦ estimate t))
    _ = (S.card:ℝ)*q^(9/2:ℝ) := by rw [←Finset.sum_filter];simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (Real.rpow_nonneg pos _)

set_option maxHeartbeats 700000 in
theorem rankThree_factor_regular_sum : ∃ (K : ℝ) (p₀ : ℕ),0<K ∧
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (c : Poly k 3),c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) →
    ∀ (l : Dual k (Vec k 3)) (L : Vec k 6 →ₗ[k] Vec k 3),l≠0 →
    (∀ x,L (M *ᵥ x)=0) → (∀ t,L (quadricZeroCentreOutputs B t)=l t • t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (d v : Vec k 6) (p w : Vec k 3),
    let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0}
    let q := residueSize k
    ‖quadricRegularCentreScalarPiece F O ψ d v p w‖≤
      2*q^(9/2:ℝ)+if ∃ μ : k,p=μ • L v then K*q^5 else 0 := by
  obtain ⟨K,e,pos,plane⟩ := rankThree_factor_spike_pair
  refine ⟨K,max e 2,pos,?_⟩
  intro k _ _ _ _ char F hom M sym rank B bh c ch model l L nl kill out ψ nt d v p w O q
  let h := Fin.append d p
  let η := Fin.append v w
  let flag := fun b r : k ↦ spike L v l p b r
  let count : ℝ := if ∃ μ : k,p=μ • L v then 1 else 0
  let q₀ := (2:ℝ)*q^(9/2:ℝ)
  let amp (b r : k) := phaseSum ψ {x | appendMask {x | back (m:=6) x∈O} h x ∧
      (b*r*(b+r)≠0 ∧ quadricCentreCoefficient (back (m:=6) x) p b r≠0)}
    (fun x ↦ b*eval x F+r*eval (x+h) F+dot η x)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have readV : front (n:=3) η=v := funext (Fin.append_left v w)
  have readP : back (m:=6) h=p := funext (Fin.append_right d p)
  have estimate (b r : k) : ‖amp b r‖≤q₀+if flag b r then K*q^6 else 0 := by
    by_cases hit : flag b r
    · have live : spike L (front (n:=3) η) l (back (m:=6) h) b r := by
        rwa [readV,readP]
      have bound := plane k ((le_max_left ..).trans_lt char) F hom M sym rank B bh c ch model l L nl kill out h η b r live ψ nt
      have val : ‖amp b r‖≤K*q^6 := by
        dsimp only at bound
        rw [readP] at bound
        change ‖phaseSum ψ {x | appendMask {x | back (m:=6) x∈O} h x ∧
          (b*r*(b+r)≠0 ∧ quadricCentreCoefficient (back (m:=6) x) p b r≠0)}
          (fun x ↦ b*eval x F+r*eval (x+h) F+dot η x)‖≤K*q^6
        have masks : {x | appendMask {x | back (m:=6) x∈O} h x ∧
          (b*r*(b+r)≠0 ∧ quadricCentreCoefficient (back (m:=6) x) p b r≠0)} =
          {x | appendMask {x | back (m:=6) x∈O} h x ∧ quadricCentreCoefficient (back (m:=6) x) p b r≠0} := by
          ext x
          exact and_congr_right (fun _ ↦ and_iff_right hit.1)
        rw [masks]
        exact bound
      rw [ite_eq_left hit]
      exact val.trans (le_add_of_nonneg_left (by dsimp [q₀];positivity))
    · rw [ite_eq_right hit,add_zero]
      exact rankThree_factor_thin_pair F M sym rank B _ model l L nl kill out d v p w b r hit ψ nt (by omega)
  have counts (b : k) : ((Finset.univ.filter (flag b)).card:ℝ)≤count := by
    by_cases possible : ∃ μ : k,p=μ • L v
    · rw [show count=1 from ite_eq_left possible]
      exact_mod_cast spike_unique L l v p b
    · have empty : Finset.univ.filter (flag b)=∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun r mem ↦ possible (spike_support L l v p (Finset.mem_filter.mp mem).2))
      simp [empty,count,possible]
  have inner (b : k) : ‖∑ r : k,amp b r‖≤q*q₀+count*(K*q^6) := by
    apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun r _ ↦ estimate b r)).trans ?_)
    rw [Finset.sum_add_distrib,←Finset.sum_filter]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have nonneg : 0≤K*q^6 := by positivity
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (counts b) nonneg)
  rw [quadricRegularCentreScalarPiece,scalarPiece,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  change q⁻¹^2*‖∑ b : k,∑ r : k,amp b r‖≤_
  calc
    _ ≤ q⁻¹^2*(∑ _b : k,(q*q₀+count*(K*q^6))) := mul_le_mul_of_nonneg_left
      ((norm_sum_le ..).trans (Finset.sum_le_sum (fun b _ ↦ inner b))) (sq_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change q⁻¹^2*(q*(q*q₀+count*(K*q^6))) = _
      by_cases possible : ∃ μ : k,p=μ • L v <;> simp [count,possible,q₀] <;> field_simp [qp.ne']

end DimensionGrowth.QuadricRegularFactor
