/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFiveRadicalSupport
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRadical
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricManyRadicalRows
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! The scalar sweep through five independent radical outputs. The nonzero
levels are finite and the zero level fixes the second scalar unless both
its radical displacement and frequency vanish. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}

private def free (M : Mat k N) (B : Fin N → Poly k 3) (v : Vec k N) (p : Vec k 3) :=
  ∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0

private def spike (M : Mat k N) (B : Fin N → Poly k 3) (E : Set M.mulVecLin.ker) (v : Vec k N) (p : Vec k 3) (b r : k) :=
  b*r*(b+r)≠0 ∧ ∀ c∈E,c.val ⬝ᵥ v+(b*r/(b+r))*eval p (quadricRadicalOutputMap M B c)=0

omit [NeZero (2:k)] in
private theorem spikeUnique (M : Mat k N) (B : Fin N → Poly k 3) (E : Set M.mulVecLin.ker) (v : Vec k N) (p : Vec k 3)
    (ordinary : ¬∀ c∈E,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0) (b : k) : (Finset.univ.filter (spike M B E v p b)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro r hr s hs
  obtain ⟨br,zr⟩ := (Finset.mem_filter.mp hr).2
  obtain ⟨bs,zs⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨c,hc,nz⟩ : ∃ c∈E,eval p (quadricRadicalOutputMap M B c)≠0 := by
    by_contra! all
    exact ordinary (fun c hc ↦ ⟨by simpa only [all c hc,mul_zero,add_zero] using zr c hc,all c hc⟩)
  have rat := mul_right_cancel₀ nz (add_left_cancel ((zr c hc).trans (zs c hc).symm))
  have bnr := right_ne_zero_of_mul br
  have bns := right_ne_zero_of_mul bs
  have bn := left_ne_zero_of_mul (left_ne_zero_of_mul br)
  field_simp [bnr,bns] at rat
  apply mul_left_cancel₀ bn
  linear_combination rat

omit [NeZero (2:k)] in
theorem quadricRegularCentre_scalarSweepOn_bound (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (E : Set M.mulVecLin.ker) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p η : Vec k 3)
    (ordinary : ¬∀ c∈E,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0)
    (u : ℝ) (hu : 0≤u)
    (coarse : ∀ b r : k,b+r≠0 →
      ((Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card:ℝ)≤8*residueSize k*u)
    (other : ∀ b r : k,b+r≠0 →
      (∃ c∈E,c.val ⬝ᵥ v+(b*r/(b+r))*eval p (quadricRadicalOutputMap M B c)≠0) →
      ((Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card:ℝ)≤8*u) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p η‖≤(16*u)*residueSize k^((N:ℝ)-M.rank/2) := by
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let K (b r : k) : ℝ := 8*u+if spike M B E v p b r then 8*q*u else 0
  have kp (b r : k) : 0≤K b r := by dsimp [K];split <;> positivity
  have bound := quadricRegularCentre_bound_of_scalarFibreCards F M sym B C model O ψ nt odd d v p η K kp
    (fun b r good ↦ by
      have den := right_ne_zero_of_mul good
      by_cases sp : spike M B E v p b r
      · rw [show K b r=8*u+8*q*u from by simp [K,sp]]
        exact (coarse b r den).trans (le_add_of_nonneg_left (by positivity))
      · have miss : ∃ c∈E,c.val ⬝ᵥ v+(b*r/(b+r))*eval p (quadricRadicalOutputMap M B c)≠0 := by
          by_contra! all
          exact sp ⟨good,all⟩
        rw [show K b r=8*u from by simp [K,sp]]
        exact other b r den miss)
  have fixed (b : k) : (∑ r : k,K b r)≤16*q*u := by
    simp only [K,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.sum_filter]
    have ub : (((Finset.univ.filter (spike M B E v p b)).card:ℕ):ℝ)≤1 := by exact_mod_cast spikeUnique M B E v p ordinary b
    change q*(8*u)+_≤16*q*u
    nlinarith [mul_le_mul_of_nonneg_right ub (show 0≤8*q*u by positivity)]
  have all := Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset k)) ↦ fixed b)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  apply bound.trans
  change q⁻¹^2*(∑ b : k,∑ r : k,K b r)*q^α≤(16*u)*q^α
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg qp.le _)
  apply (mul_le_mul_of_nonneg_left all (sq_nonneg q⁻¹)).trans_eq
  change q⁻¹^2*(q*(16*q*u))=16*u
  field_simp

omit [NeZero (2:k)] in
theorem quadricRegularCentre_scalarSweep_bound (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p η : Vec k 3)
    (ordinary : ¬∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0)
    (u : ℝ) (hu : 0≤u)
    (coarse : ∀ b r : k,b+r≠0 →
      ((Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card:ℝ)≤8*residueSize k*u)
    (other : ∀ b r : k,b+r≠0 →
      (∃ c : M.mulVecLin.ker,c.val ⬝ᵥ v+(b*r/(b+r))*eval p (quadricRadicalOutputMap M B c)≠0) →
      ((Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card:ℝ)≤8*u) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p η‖≤(16*u)*residueSize k^((N:ℝ)-M.rank/2) := by
  apply quadricRegularCentre_scalarSweepOn_bound F M sym B Set.univ C model O ψ nt odd d v p η
    (by simpa only [Set.mem_univ,true_implies] using ordinary) u hu coarse
  intro b r den miss
  exact other b r den (by simpa only [Set.mem_univ,true_and] using miss)

theorem quadricRegularCentre_fiveRadical_ordinary (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (five : M.rank+5≤N) (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p η : Vec k 3)
    (ordinary : ¬∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p η‖≤16*residueSize k^((N:ℝ)-M.rank/2) := by
  have cap (b r : k) (den : b+r≠0) := quadricRegularRadical_fibreCard M sym B bh ess (by omega) d v p b r den
  have h := quadricRegularCentre_scalarSweep_bound F M sym B C model O ψ nt odd d v p η ordinary 1 (by norm_num)
    (fun b r den ↦ by rw [mul_one];change _≤8*(Fintype.card k:ℝ);exact_mod_cast (cap b r den).1)
    (fun b r den miss ↦ by rw [mul_one];exact_mod_cast (cap b r den).2.1 five miss)
  simpa only [mul_one] using h

theorem quadricRegularCentre_fiveRadical_fitsFifth (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (five : M.rank+5≤N) (rank : 3≤M.rank) (budget : N+1≤3*M.rank)
    (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    let n := N+3
    fitsFifth (fun z : Vec k (n+n) ↦ quadricRegularCentreScalarPiece F O ψ (front (front z)) (front (back z))
      (back (front z)) (back (back z))) 16 ((n+n)+((n+n)+1)+1) := by
  intro n
  let α := (N:ℝ)-M.rank/2
  obtain ⟨T,cx,cd,support⟩ := quadricFiveRadical_freeSupport M B bh ess five
  let j := N-M.rank+1
  have jp : j≠0 := by dsimp [j];omega
  let rows : List (ℝ×ℕ) := [(α,0),(1+α,j)]
  let D (r : ℝ×ℕ) := if r.2=0 then Set.univ else T
  let whole : Chart (Alg k) (n+n) := ⟨[],[]⟩
  have space : complexity (Set.univ : Set (Vec (Alg k) (n+n))) ((n+n)+((n+n)+1)+1) :=
    ⟨by omega,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  refine ⟨rows,by simp [rows,n];omega,?_,D,?_,?_⟩
  · intro a ha
    rcases (by simpa [rows] using ha : a=(α,0) ∨ a=(1+α,j)) with rfl|rfl
    · change 6*α-(0:ℕ)≤5*((N+3:ℕ):ℝ)-16
      have h : (N:ℝ)+1≤3*M.rank := by exact_mod_cast budget
      dsimp [α];push_cast;linarith
    · change 6*(1+α)-(j:ℝ)≤5*((N+3:ℕ):ℝ)-16
      have eq : (j:ℝ)+M.rank=N+1 := by exact_mod_cast (show j+M.rank=N+1 by dsimp [j];omega)
      have h : (3:ℝ)≤M.rank := by exact_mod_cast rank
      dsimp [α];push_cast;linarith
  · intro a ha
    rcases (by simpa [rows] using ha : a=(α,0) ∨ a=(1+α,j)) with rfl|rfl
    · exact ⟨space,Or.inr ⟨Nat.zero_le _,by simp [D,affineDim_univ]⟩⟩
    · simpa [D,jp,j] using And.intro cx cd
  · intro z
    let h : Vec k n := front z
    let w : Vec k n := back z
    let d : Vec k N := front h
    let v : Vec k N := front w
    let p : Vec k 3 := back h
    let η : Vec k 3 := back w
    by_cases all : free M B v p
    · refine ⟨(1+α,j),by simp [rows],?_,?_⟩
      · have hit := support d v p η all
        rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v η=w from Fin.append_castAdd_natAdd,
          show Fin.append h w=z from Fin.append_castAdd_natAdd] at hit
        change geomGrid (D (1+α,j)) z
        simpa only [D,ite_eq_right jp] using hit
      · let q := residueSize k
        have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
        have coarse := quadricRegularCentre_bound_of_fibreCard F M sym B C model O ψ nt odd d v p η (8*q) (by positivity)
          (fun b r den ↦ by
            change _≤8*(Fintype.card k:ℝ)
            exact_mod_cast (quadricRegularRadical_fibreCard M sym B bh ess (by omega) d v p b r den).1)
        change _≤16*q^((1:ℝ)+α)
        rw [Real.rpow_add qp,Real.rpow_one,←mul_assoc]
        exact coarse.trans (mul_le_mul_of_nonneg_right (by nlinarith [qp]) (Real.rpow_nonneg qp.le _))
    · exact ⟨(α,0),by simp [rows],Set.mem_univ _,quadricRegularCentre_fiveRadical_ordinary F M sym B bh ess five C model O ψ nt odd d v p η all⟩

end DimensionGrowth
