/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicCoordinates
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedRowSum

/-! On a conic-image flag the original two-scalar sweep loses a full
parameter unless its whole affine line of levels lies on the square cone. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open RegularRadical

def QuadricConicFrame.freeSweep {k : Type} [Field k] {N : ℕ} {M : Mat k N} {B : Fin N → Poly k 3}
    (V : QuadricConicFrame M B) (v : Vec k N) (p : Vec k 3) : Prop :=
  disc (V.frequency v)=0 ∧ QuadricConicFrame.mixed (V.frequency v) (Fin.tail (V.coordinates p))=0

theorem quadricConic_sparseRegular_bound {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (V : QuadricConicFrame M B) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p l : Vec k 3) (sparse : ¬V.freeSweep v p) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p l‖≤4*residueSize k^((N:ℝ)-M.rank/2) := by
  let w := V.frequency v
  let m := QuadricConicFrame.mixed w (Fin.tail (V.coordinates p))
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let live (b r : k) := b*r*(b+r)≠0 ∧ disc w+(b*r/(b+r))*m=0
  let K (b r : k) : ℝ := if live b r then 4*q else 0
  have nonneg (b r) : 0≤K b r := by dsimp [K];split <;> positivity
  have bound := quadricRegularCentre_bound_of_scalarFibreCards F M sym B C model O ψ nt odd d v p l K nonneg (by
    intro b r good
    let S := univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
    change (S.card:ℝ)≤K b r
    rcases S.eq_empty_or_nonempty with emp|hit
    · simpa only [emp,card_empty,Nat.cast_zero] using nonneg b r
    obtain ⟨t,ht⟩ := hit
    have den := right_ne_zero_of_mul good
    have on : live b r := ⟨good,V.sweepEquation sym bh d v p t b r den (mem_filter.mp ht).2⟩
    obtain ⟨a,cap,_⟩ := quadricRegularRadical_levelCard M sym B bh d v p b r den ⟨t,ht⟩
    rw [show K b r=4*q from ite_eq_left on]
    change (S.card:ℝ)≤4*(Fintype.card k:ℝ)
    exact_mod_cast cap.trans (V.levelCard a))
  have one (b : k) : (univ.filter (live b)).card≤1 := by
    apply card_le_one.mpr
    intro r hr s hs
    obtain ⟨br,er⟩ := (mem_filter.mp hr).2
    obtain ⟨bs,es⟩ := (mem_filter.mp hs).2
    have nm : m≠0 := fun z ↦ sparse ⟨by simpa only [z,mul_zero,add_zero] using er,z⟩
    have same := mul_right_cancel₀ nm (add_left_cancel (er.trans es.symm))
    have denr := right_ne_zero_of_mul br
    have dens := right_ne_zero_of_mul bs
    have nb := left_ne_zero_of_mul (left_ne_zero_of_mul br)
    field_simp [denr,dens] at same
    apply mul_left_cancel₀ nb
    linear_combination same
  have fixed (b : k) : (∑ r : k,K b r)≤4*q := by
    simp only [K,←sum_filter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast one b : (((univ.filter (live b)).card:ℕ):ℝ)≤1)
      (by positivity : 0≤4*q)).trans_eq (one_mul _)
  have sum := sum_le_sum (fun b (_ : b∈(univ : Finset k)) ↦ fixed b)
  simp only [sum_const,card_univ,nsmul_eq_mul] at sum
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg qp.le _)
  apply (mul_le_mul_of_nonneg_left sum (sq_nonneg q⁻¹)).trans_eq
  change q⁻¹^2*(q*(4*q))=4
  field_simp

theorem nineRankThree_conicSparse_regularRows {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=3) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (V : QuadricConicFrame M B) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    fitsFifth (fun z : Vec k (9+9) ↦ if V.freeSweep (front (n:=3) (back (m:=9) z)) (back (m:=6) (front (n:=9) z)) then 0 else
      quadricRegularCentreScalarPiece F O ψ (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
        (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) 4 56 := by
  apply fitsFifth_of_finiteSupports (b:=19) (fun _ : Unit ↦ ((9/2:ℝ),0)) (fun _ ↦ Set.univ)
  · intro i;norm_num
  · intro i;decide
  · intro i;exact NineRegular.wholeSize
  · intro i;exact Or.inr ⟨by decide,by simp [affineDim_univ]⟩
  intro z
  refine ⟨(),Set.mem_univ _,?_⟩
  split_ifs with fr
  · rw [norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have est := quadricConic_sparseRegular_bound F M sym B bh V C model O ψ nt odd (front (n:=3) (front (n:=9) z)) _ _ (back (m:=6) (back (m:=9) z)) fr
  rw [rank] at est
  convert est using 2
  norm_num

end DimensionGrowth
