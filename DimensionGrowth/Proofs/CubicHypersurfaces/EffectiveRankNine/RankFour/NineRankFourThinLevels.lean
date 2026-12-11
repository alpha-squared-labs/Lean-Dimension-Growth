/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPhysicalPairs

/-! The quadric-span count in effective rank nine, transverse rank four. Every nonzero radical level, and
the zero level without a common ground factor, has O(q) normal points.
The original physical fixed pair includes both endpoint tests. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix Finset DimensionGrowth.Pencil
open scoped Classical
namespace DimensionGrowth.NineRankFour

def regularBase {k : Type} [Field k] (M : Mat k 6) (B : Fin 6 → Poly k 3) : Prop :=
  ∀ L : Poly k 3,L.IsHomogeneous 1 → L≠0 → ∃ g∈(quadricRadicalOutputMap M B).range,¬L∣g

def thin {k : Type} [Field k] (M : Mat k 6) (B : Fin 6 → Poly k 3)
    (v : Vec k 6) (p : Vec k 3) (b r : k) : Prop :=
  regularBase M B ∨ ∃ c : M.mulVecLin.ker,c.val ⬝ᵥ v+b*r/(b+r)*eval p (quadricRadicalOutputMap M B c)≠0

theorem thin_pair {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (h w : Vec k 9) (s : Vec k 2)
    (selected : thin M B (front (n:=3) w) (back (m:=6) h) (s 0) (s 1)) :
    ‖quadricPhysicalPair F ψ h w s‖≤8*residueSize k^(5:ℝ) := by
  by_cases ok : s 0*s 1*(s 0+s 1)≠0
  swap
  · rw [quadricPhysicalPair,ite_eq_right ok,norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let p := back (m:=6) (n:=3) h
  let d := front (n:=3) h
  let v := front (n:=3) w
  let l := back (m:=6) (n:=3) w
  let Z := univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p (s 0) (s 1)∈M.mulVecLin.range
  have two : M.rank+2≤6 := by omega
  have cap : Z.card≤8*Fintype.card k := by
    by_cases yes : ∃ c : M.mulVecLin.ker,c.val ⬝ᵥ v+s 0*s 1/(s 0+s 1)*eval p (quadricRadicalOutputMap M B c)≠0
    · exact quadricRegularRadical_nonzeroCard M sym B bh ess two d v p (s 0) (s 1) (right_ne_zero_of_mul ok) yes
    have base := selected.resolve_right yes
    rcases Z.eq_empty_or_nonempty with empty|hit
    · simp [empty]
    obtain ⟨z,le,comp⟩ := quadricRegularRadical_levelCard M sym B bh d v p (s 0) (s 1) (right_ne_zero_of_mul ok) hit
    let V := (quadricRadicalOutputMap M B).range
    have size := quadricRadicalOutput_finrank M B ess
    have hom (g : Poly k 3) (hg : g∈V) := quadricRadicalOutput_homogeneous M B bh g hg
    obtain ⟨fin,num⟩ := ternaryQuadrics_regularBase V (by change 2≤finrank k (quadricRadicalOutputMap M B).range;omega) hom base
    have zero (g : Poly k 3) (hg : g∈V) : eval z g=0 := by
      obtain ⟨c,rfl⟩ := hg
      have eq := comp c
      have hv := not_ne_iff.mp (fun e ↦ yes ⟨c,e⟩)
      apply (mul_eq_zero.mp (show (s 0+s 1)*eval z (quadricRadicalOutputMap M B c)=0 by linear_combination eq-hv)).resolve_left
        (right_ne_zero_of_mul ok)
    have bound := ternaryQuadratic_zeroLevel_card V hom fin num
    have eq : {x : Vec k 3 | ∀ Q∈V,eval x Q=eval z Q}={x : Vec k 3 | ∀ Q∈V,eval x Q=0} :=
      Set.ext fun x ↦ forall_congr' fun Q ↦ forall_congr' fun hQ ↦ by rw [zero Q hQ]
    rw [eq] at le
    have pos := Fintype.card_pos (α:=k)
    exact le.trans (bound.trans (by omega))
  have K := quadricPhysicalPair_fibreBound F M sym B C model ψ nt odd d v p l s
  change ‖quadricPhysicalPair F ψ (Fin.append d p) (Fin.append v l) s‖≤(Z.card:ℝ)*_ at K
  rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd,rk] at K
  have lim : (Z.card:ℝ)≤8*residueSize k := by change (Z.card:ℝ)≤8*(Fintype.card k:ℝ);exact_mod_cast cap
  norm_num at K ⊢
  exact K.trans ((mul_le_mul_of_nonneg_right lim (pow_nonneg (Nat.cast_nonneg _) 4)).trans_eq (by ring))

theorem thin_rows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
      ∀ (B : Fin 6 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦ scalarPlaneAverage (fun s ↦
        if thin M B (front (n:=3) (back z)) (back (m:=6) (front z)) (s 0) (s 1)
        then quadricPhysicalPair F ψ (front z) (back z) s else 0)) A b := by
  obtain ⟨A,b,p,nn,rows⟩ := nineRegular_selectedPhysicalRows projection 8 (by norm_num)
  refine ⟨A,b,max p 2,nn,?_⟩
  intro k _ _ _ char F hom M sym rk B bh ess C model ψ nt
  apply rows k ((le_max_left ..).trans_lt char) F hom ψ nt
  · intro z s;split_ifs <;> simp
  · intro z s
    split_ifs with yes
    · exact thin_pair F M sym rk B bh ess C model ψ nt (by omega) _ _ s yes
    · rw [norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- If the two radical quadrics have no common ground linear factor, the
physical table controls the entire original regular-centre average. -/
theorem regular_rows_of_noFactor (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
      ∀ (B : Fin 6 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      regularBase M B → ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
          (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
          (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨A,b,p,nn,rows⟩ := thin_rows projection
  refine ⟨A,b,p,nn,?_⟩
  intro k _ _ _ char F hom M sym rk B bh ess base C model ψ nt
  have fit := rows k char F hom M sym rk B bh ess C model ψ nt
  simpa only [thin,base,true_or,ite_true,quadricPhysical_regularAverage] using fit

end DimensionGrowth.NineRankFour
