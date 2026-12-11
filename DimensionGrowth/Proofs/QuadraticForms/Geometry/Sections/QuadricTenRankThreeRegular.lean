/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricFreePairHighSupport
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourRadicalRows
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarProjection
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! At rank three, four radical outputs supply three fixed scalar tests.
Off their free locus the original scalar sweep is finite. The free
contribution is projected from its original physical Fourier support. -/
public noncomputable section
open Module MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem quadricTen_rankThree_regularRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p₀<ringChar k →
    ∀ (F : Poly k (7+3)),F.IsHomogeneous 3 → ∀ (M : Mat k 7),M.IsSymm → M.rank=3 →
    ∀ (B : Fin 7 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (C : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (10+10) ↦
      quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ (front (n:=3) (front (n:=10) z))
        (front (n:=3) (back (m:=10) z)) (back (m:=7) (n:=3) (front (n:=10) z)) (back (m:=7) (n:=3) (back (m:=10) z))) A b := by
  obtain ⟨e,p,A,high⟩ := quadricFreePair_highSupport
  let K := max 16 (A:ℝ)
  have nn : 0≤K := (by norm_num : (0:ℝ)≤16).trans (le_max_left ..)
  obtain ⟨D,b,nD,project⟩ := MovingRadical.supportedScalarProjection_unmasked projection 8 e 43 5 2 (by decide)
    (by decide) (by decide) 6 (13/2) K nn (by norm_num) (by norm_num)
  refine ⟨16+D,21+b,max p 2,by linarith,?_⟩
  intro k _ _ _ char F hom M sym rank B bh ess C model ψ nt
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have odd : ringChar k≠2 := by omega
  obtain ⟨E,re,finite⟩ := quadricFourRadical_subsystem M sym B bh ess (by omega)
  obtain ⟨T,cT,jT,support⟩ := quadricRadical_subsystemFreeSupport M B bh ess E (by omega)
  obtain ⟨c,mem,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show E≠⊥ from fun eq ↦ by rw [eq,finrank_bot] at re;omega)
  have hit : ∃ t : Vec k 3, eval t (quadricRadicalOutputMap M B c)≠0 := by
    by_contra! none
    exact nc (Subtype.ext (ess c.val c.property (fun t ↦ (quadricRadicalOutput_eval M B c t).symm.trans (none t))))
  obtain ⟨S,cS,jS,off⟩ := high k ((le_max_left ..).trans_lt char) F hom M sym B bh C model c hit ψ nt
  let h (z : Vec k 20) := front (m:=10) (n:=10) z
  let w (z : Vec k 20) := back (m:=10) (n:=10) z
  let d (z : Vec k 20) := front (m:=7) (n:=3) (h z)
  let v (z : Vec k 20) := front (m:=7) (n:=3) (w z)
  let t (z : Vec k 20) := back (m:=7) (n:=3) (h z)
  let l (z : Vec k 20) := back (m:=7) (n:=3) (w z)
  let free (z : Vec k 20) := ∀ y∈E,y.val ⬝ᵥ v z=0 ∧ eval (t z) (quadricRadicalOutputMap M B y)=0
  let O := {t : Vec k 3 | t 0≠0}
  let G (z : Vec k 20) := quadricRegularCentreScalarPiece F O ψ (d z) (v z) (t z) (l z)
  let X (z : Vec k 20) (a : Vec k 2) := if free z then quadricPhysicalPair F ψ (h z) (w z) a else 0
  have mean (z : Vec k 20) : scalarPlaneAverage (X z)=if free z then G z else 0 := by
    by_cases yes : free z
    · simp only [X,yes,ite_true,quadricPhysical_regularAverage];rfl
    · simp [X,yes,scalarPlaneAverage]
  have cap (z : Vec k 20) (a : Vec k 2) (den : a 0+a 1≠0) := (quadricRegularRadical_fibreCard M sym B bh ess (by omega)
    (d z) (v z) (t z) (a 0) (a 1) den).1
  have bound (z a) : ‖X z a‖≤K*q^(13/2:ℝ) := by
    by_cases yes : free z
    swap
    · rw [show X z a=0 from ite_eq_right yes,norm_zero];exact mul_nonneg nn (Real.rpow_nonneg qp.le _)
    rw [show X z a=_ from ite_eq_left yes]
    by_cases live : a 0*a 1*(a 0+a 1)≠0
    swap
    · rw [quadricPhysicalPair,ite_eq_right live,norm_zero];exact mul_nonneg nn (Real.rpow_nonneg qp.le _)
    have each := quadricPhysicalPair_fibreBound F M sym B C model ψ nt odd (d z) (v z) (t z) (l z) a
    rw [show Fin.append (d z) (t z)=h z from Fin.append_castAdd_natAdd,show Fin.append (v z) (l z)=w z from Fin.append_castAdd_natAdd] at each
    have num := cap z a (right_ne_zero_of_mul live)
    have real : ((univ.filter fun y : Vec k 3 ↦ quadricCentreFrequency M B (d z) (v z) y (t z) (a 0) (a 1)∈M.mulVecLin.range).card:ℝ)≤8*q := by
      change _≤8*(Fintype.card k:ℝ)
      exact_mod_cast num
    apply each.trans
    apply (mul_le_mul_of_nonneg_right real (Real.rpow_nonneg qp.le _)).trans
    rw [rank]
    change 8*q*q^((7:ℝ)-3/2)≤K*q^(13/2:ℝ)
    rw [show (13/2:ℝ)=1+(7-3/2) by norm_num,Real.rpow_add qp,Real.rpow_one,←mul_assoc]
    gcongr
    exact (by norm_num : (8:ℝ)≤16).trans (le_max_left ..)
  have exceptional := project k T S X cT (codim_subset Set.Subset.rfl jT (by omega)) cS jS (by
    intro z alive
    have yes : free z := by by_contra no;exact alive (by simp [mean,no])
    have land := support (d z) (v z) (t z) (l z) yes
    rw [show Fin.append (d z) (t z)=h z from Fin.append_castAdd_natAdd,show Fin.append (v z) (l z)=w z from Fin.append_castAdd_natAdd,
      show Fin.append (h z) (w z)=z from Fin.append_castAdd_natAdd] at land
    exact land) (fun z ↦ average_norm_le _ _ ((sum_le_sum (fun a _ ↦ bound z a)).trans_eq (by simp [q,Vec,residueSize]))) (fun z a ↦
      (bound z a).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (13/2:ℝ)≤6+1)) nn)) (by
    intro z a miss
    by_cases yes : free z
    · rw [show X z a=_ from ite_eq_left yes]
      exact (off z a (yes c mem).1 (yes c mem).2 miss).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qp.le _))
    · rw [show X z a=0 from ite_eq_right yes,norm_zero];exact mul_nonneg nn (Real.rpow_nonneg qp.le _))
  let H (z : Vec k 20) := if free z then (0:ℂ) else G z
  have gen (z) : ‖H z‖≤16*q^(11/2:ℝ) := by
    by_cases yes : free z
    · rw [show H z=0 from ite_eq_left yes,norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg qp.le _)
    rw [show H z=G z from ite_eq_right yes]
    have use := quadricRegularCentre_scalarSweepOn_bound F M sym B E C model O ψ nt odd (d z) (v z) (t z) (l z) yes 1 (by norm_num)
      (fun b r den ↦ by rw [mul_one];change _≤8*(Fintype.card k:ℝ);exact_mod_cast (quadricRegularRadical_fibreCard M sym B bh ess (by omega) (d z) (v z) (t z) b r den).1)
      (fun b r den missing ↦ by rw [mul_one];exact_mod_cast finite (d z) (v z) (t z) b r den missing)
    rw [rank] at use
    norm_num at use
    exact use
  let row : ℝ×ℕ := (11/2,0)
  let whole : Chart (Alg k) 20 := ⟨[],[]⟩
  have ordinary : fitsFifth (n:=10) H 16 21 := by
    refine ⟨[row],by simp,?_,fun _ ↦ Set.univ,?_,?_⟩
    · intro r mem
      obtain rfl : r=row := by simpa using mem
      norm_num [row]
    · intro r mem
      obtain rfl : r=row := by simpa using mem
      exact ⟨⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩,
        Or.inr ⟨by decide,by simp [row,affineDim_univ]⟩⟩
    · intro z; exact ⟨row,by simp,Set.mem_univ _,gen z⟩
  apply (fitsFifth_add (by norm_num : (0:ℝ)≤16) nD ordinary exceptional).of_norm_le
  intro z
  change ‖G z‖≤‖H z+scalarPlaneAverage (X z)‖
  by_cases yes : free z <;> simp [H,mean,yes]

end DimensionGrowth
