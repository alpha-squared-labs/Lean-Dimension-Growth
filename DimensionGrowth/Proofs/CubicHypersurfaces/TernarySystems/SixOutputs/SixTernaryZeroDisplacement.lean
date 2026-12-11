/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryFullEndpoints
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricCard
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! Zero normal displacement in the nonopposite row. At a fixed nonzero
sum of the two scalars, the input lies in one quadratic fibre. Summing
on the other scalar deletes only the two endpoint values. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
/-- Each prescribed rational output value in the six-ternary normal
frame has at most eight preimages, even when the geometric coordinates
of the frame are defined over the algebraic closure. -/
theorem sixTernary_rationalLevel_card (M : NormalForms (Alg k) 3 6) (H : Vec k 3 → Vec k 6)
    (out : ∀ x, extendVec (algebraMap k (Alg k)) (H x)=M.mapValue (extendVec (algebraMap k (Alg k)) x))
    (y : Vec k 6) : ({x | H x=y} : Set (Vec k 3)).ncard≤8 := by
  let φ := algebraMap k (Alg k)
  let free := sixTernary_base_empty M
  have inj : Function.Injective (extendVec φ (n:=3)) := fun _ _ e ↦ funext fun i ↦ φ.injective (congrFun e i)
  have toLevel : Set.MapsTo (extendVec φ) {x | H x=y} (M.fiber (extendVec φ y)) :=
    fun x hx ↦ (out x).symm.trans (congrArg (extendVec φ) hx)
  exact (Set.ncard_le_ncard_of_injOn _ toLevel inj.injOn (M.baseFree_fibre_finite free _)).trans
    (M.baseFree_fibre_card free _)

private theorem removeTwo (ψ : AddChar k ℂ) (nt : ψ≠1) (s A L : k) (an : A≠0) :
    ‖∑ r : k, if r≠0 ∧ r≠s then ψ (r*A+L) else 0‖≤2 := by
  let f (r : k) := ψ (r*A+L)
  have cancel : (∑ r : k, f r)=0 := by
    simp only [f,AddChar.map_add_eq_mul,←Finset.sum_mul,mul_comm _ A,sum_char_mul ψ nt,an,ite_false,zero_mul]
  let E : Finset k := {0,s}
  let g (r : k) : ℂ := if r≠0 ∧ r≠s then ψ (r*A+L) else 0
  have same : (∑ r,g r)=(∑ r,g r)-∑ r,f r := by rw [cancel,sub_zero]
  change ‖∑ r,g r‖≤2
  rw [same,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ r : k, (if r∈E then (1:ℝ) else 0) := Finset.sum_le_sum (fun r _ ↦ by
      by_cases on : r≠0 ∧ r≠s
      · simp [on,f,g,E]
      · have mem : r∈E := by simp only [E,Finset.mem_insert,Finset.mem_singleton]; tauto
        simp [on,mem,f,g,AddChar.norm_apply])
    _ = (E.card:ℝ) := by simp
    _ ≤ 2 := Nat.cast_le.mpr (show E.card≤2 from Finset.card_le_two)

/-- For zero normal displacement the original unmasked scalar piece
costs at most (16q^5) unless the free displacement annihilates the
output covector. This also covers empty quadratic fibres. -/
theorem sixTernary_zeroNormalPhase (F : Poly k 9) (e : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3))
    (M : NormalForms (Alg k) 3 6) (H : Vec k 3 → Vec k 6) (G : Vec k 3 → k)
    (out : ∀ x, extendVec (algebraMap k (Alg k)) (H x)=M.mapValue (extendVec (algebraMap k (Alg k)) x))
    (form : ∀ a x, eval (e.symm (a,x)) F=dot a (H x)+G x) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k 9) (zero : (e h).2=0) (off : dot (e h).1 (normalCovector e l)≠0) :
    ‖scalarPiece ψ F Set.univ (fun _ _ b r ↦ b*r*(b+r)≠0) h l‖ ≤ 16*residueSize k^5 := by
  let c := (e h).1
  let v := normalCovector e l
  let w := tangentCovector e l
  let C (x : Vec k 3) := dot c (H x)
  let phase (b r : k) (x : Vec k 3) : ℂ := if b*r*(b+r)≠0 ∧ b • H x+r • H x= -v
    then ψ (b*G x+r*(C x+G x)+dot w x) else 0
  let row (s : k) (x : Vec k 3) := ∑ r : k, phase (s-r) r x
  have each (s : k) (x : Vec k 3) : ‖row s x‖ ≤ if s≠0 ∧ s • H x= -v then (2:ℝ) else 0 := by
    have scalar (r : k) : (s-r)*r*(s-r+r)≠0 ∧ (s-r) • H x+r • H x= -v ↔
        (s≠0 ∧ s • H x= -v) ∧ r≠0 ∧ r≠s := by
      rw [←add_smul,sub_add_cancel,mul_ne_zero_iff,mul_ne_zero_iff,sub_ne_zero]
      tauto
    by_cases hit : s≠0 ∧ s • H x= -v
    · have nc : C x≠0 := by
        intro bad
        apply off
        change dot c v=0
        have eq := congrArg (dot c) hit.2
        change c ⬝ᵥ s • H x = c ⬝ᵥ (-v) at eq
        rw [dotProduct_smul,dotProduct_neg,show c ⬝ᵥ H x=0 from bad,smul_zero,zero_eq_neg] at eq
        exact eq
      have ok (r : k) : (s-r)*r*(s-r+r)≠0 ∧ (s-r) • H x+r • H x= -v ↔ r≠0 ∧ r≠s :=
        (scalar r).trans ⟨And.right,fun h ↦ ⟨hit,h⟩⟩
      rw [ite_eq_left hit]
      simp only [row,phase,ok]
      have val (r : k) : (s-r)*G x+r*(C x+G x)+dot w x=r*C x+(s*G x+dot w x) := by ring
      simp_rw [val]
      exact removeTwo ψ nt s _ _ nc
    · have none (r : k) : ¬((s-r)*r*(s-r+r)≠0 ∧ (s-r) • H x+r • H x= -v) :=
        fun z ↦ hit ((scalar r).mp z).1
      rw [ite_eq_right hit]
      simp only [row,phase,none,ite_false,Finset.sum_const_zero,norm_zero,le_refl]
  have single (s : k) : ‖∑ x,row s x‖ ≤ 16 := by
    apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun x _ ↦ each s x)).trans ?_)
    by_cases nz : s=0
    · simp [nz]
    let y := s⁻¹ • (-v)
    let T : Finset (Vec k 3) := Finset.univ.filter (fun x ↦ H x=y)
    have equiv (x : Vec k 3) : s • H x= -v ↔ H x=y := by
      constructor
      · intro h; dsimp only [y]; rw [←h,inv_smul_smul₀ nz]
      · intro h; rw [h]; exact smul_inv_smul₀ nz _
    have ok (x) : (s≠0 ∧ s • H x= -v) ↔ H x=y := ⟨fun h ↦ (equiv x).mp h.2,fun h ↦ ⟨nz,(equiv x).mpr h⟩⟩
    simp_rw [ok]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have card : (T.card:ℝ)≤8 := by
      have same : ({x | H x=y} : Set (Vec k 3))=T := by ext; simp [T]
      have nat := sixTernary_rationalLevel_card M H out y
      rw [same,Set.ncard_coe_finset] at nat
      exact_mod_cast nat
    change (T.card:ℝ)*2≤16
    linarith
  have total : (∑ b,∑ r,∑ x,phase b r x)=∑ s,∑ x,row s x := by
    rw [Finset.sum_comm]
    have translate (r : k) : (∑ b,∑ x,phase b r x)=∑ s,∑ x,phase (s-r) r x :=
      ((Equiv.subRight r).sum_comp (fun b ↦ ∑ x,phase b r x)).symm
    simp_rw [translate]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
  have cap : ‖∑ s,∑ x,row s x‖ ≤ (Fintype.card k:ℝ)*16 :=
    (norm_sum_le ..).trans ((Finset.sum_le_sum (fun s _ ↦ single s)).trans_eq (by simp [nsmul_eq_mul]))
  have raw := normalPair_sumCoordinates F e H G form ψ nt h l
  dsimp only at raw
  simp only [zero,add_zero] at raw
  change _ = (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^6*(∑ b,∑ r,∑ x,phase b r x) at raw
  rw [raw,total,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  have q : (Fintype.card k:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have factor : (Fintype.card k:ℝ)⁻¹^2*(Fintype.card k:ℝ)^6=(Fintype.card k:ℝ)^4 := by field_simp
  rw [factor]
  exact (mul_le_mul_of_nonneg_left cap (by positivity)).trans_eq (by dsimp only [residueSize];ring)

end DimensionGrowth
