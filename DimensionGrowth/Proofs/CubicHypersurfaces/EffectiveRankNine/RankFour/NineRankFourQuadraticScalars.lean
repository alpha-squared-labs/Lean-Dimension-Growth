/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRegularFibres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The dual quadratic form of a translated tangent lift is quadratic
in the original parameter br/(b+r). A nonzero such polynomial costs
at most two live scalar partners for each first scalar. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k] [Fintype k]

theorem quadraticScalarCount (M : Mat k 6) (sym : M.IsSymm) (y g : Vec k 6)
    (varying : ∃ U : k,quad M (y+U • g)≠0) :
    (univ.filter fun s : Vec k 2 ↦ s 0*s 1*(s 0+s 1)≠0 ∧
      quad M (y+(s 0*s 1/(s 0+s 1)) • g)=0).card≤2*Fintype.card k := by
  let P : Polynomial k := Polynomial.C (quad M g)*Polynomial.X^2+
    Polynomial.C (2*dot g (M*ᵥy))*Polynomial.X+Polynomial.C (quad M y)
  have val (U : k) : P.eval U=quad M (y+U • g) := by
    rw [add_comm y,Pencil.quad_expand M sym]
    simp [P]
    ring
  have nz : P≠0 := by
    obtain ⟨U,hit⟩ := varying
    intro z; exact hit ((val U).symm.trans (z ▸ Polynomial.eval_zero))
  have deg : P.natDegree≤2 := by
    exact Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_C_mul_le .. |>.trans (by simp))
        (Polynomial.natDegree_C_mul_le .. |>.trans (by simp))) (by simp)
  let U (s : Vec k 2) := s 0*s 1/(s 0+s 1)
  let good := univ.filter fun s : Vec k 2 ↦ s 0*s 1*(s 0+s 1)≠0 ∧ quad M (y+U s • g)=0
  have count : good.card≤((univ : Finset k) ×ˢ P.roots.toFinset).card := by
    apply card_le_card_of_injOn (fun s ↦ (s 0,U s))
    · intro s hs
      exact mem_product.mpr ⟨mem_univ _,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr
        ((val _).trans (mem_filter.mp hs).2.2))⟩
    · intro s hs t ht eq
      have eq0 := congrArg Prod.fst eq
      change s 0=t 0 at eq0
      have rat := congrArg Prod.snd eq
      change s 0*s 1/(s 0+s 1)=t 0*t 1/(t 0+t 1) at rat
      have av := (mem_filter.mp hs).2.1
      have bv := (mem_filter.mp ht).2.1
      have den := right_ne_zero_of_mul av
      have den' := right_ne_zero_of_mul bv
      have nb := left_ne_zero_of_mul (left_ne_zero_of_mul av)
      rw [←eq0] at den' rat
      field_simp [den,den'] at rat
      have eq1 : s 1=t 1 := by
        apply mul_left_cancel₀ nb
        linear_combination rat
      funext i;fin_cases i
      · exact eq0
      · exact eq1
  have limit := (Multiset.toFinset_card_le P.roots).trans (P.card_roots'.trans deg)
  rw [card_product,card_univ] at count
  exact count.trans ((Nat.mul_le_mul_left _ limit).trans_eq (Nat.mul_comm ..))

theorem coarse_pair [NeZero (2:k)] (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (h w : Vec k 9) (s : Vec k 2) :
    ‖quadricPhysicalPair F ψ h w s‖≤2*residueSize k^6 := by
  by_cases good : s 0*s 1*(s 0+s 1)≠0
  swap
  · rw [quadricPhysicalPair,ite_eq_right good,norm_zero]
    exact mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)
  let d := front (n:=3) h
  let p := back (m:=6) (n:=3) h
  let v := front (n:=3) w
  let l := back (m:=6) (n:=3) w
  let Z := univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p (s 0) (s 1)∈M.mulVecLin.range
  have count := quadricRegularCentre_compatible_normal_card M sym B bh ess (by omega) d v p (s 0) (s 1) (right_ne_zero_of_mul good)
  have cap : Z.card≤2*(Fintype.card k)^2 := by
    simpa only [Z,←Set.ncard_coe_finset,coe_filter,mem_univ,true_and] using count
  have lim : (Z.card:ℝ)≤2*(residueSize k)^2 := by change _≤2*(Fintype.card k:ℝ)^2;exact_mod_cast cap
  have pair := quadricPhysicalPair_fibreBound F M sym B C model ψ nt odd d v p l s
  change ‖quadricPhysicalPair F ψ (Fin.append d p) (Fin.append v l) s‖≤(Z.card:ℝ)*_ at pair
  rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd,rk,
    show ((6:ℕ):ℝ)-((4:ℕ):ℝ)/2=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at pair
  exact pair.trans ((mul_le_mul_of_nonneg_right lim (pow_nonneg (show 0≤residueSize k from Nat.cast_nonneg _) 4)).trans_eq (by ring))

end DimensionGrowth.NineRankFour
