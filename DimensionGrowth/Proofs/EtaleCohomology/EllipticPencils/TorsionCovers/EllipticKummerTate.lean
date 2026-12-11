/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticKummerKernel
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticCompatibleTateBases
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwoAdicTate
import Mathlib.Data.ZMod.ValMinAbs

/-! From geometric Frobenius to the integral two-adic trace.

The point-group relation gives `A² − tA + qI = 0` on the Tate module,
where `t = q+1−#E(k)`. For a nonscalar rank-two matrix the relation
determines its trace. If `A = sI`, a least absolute residue `r` of
`s mod 2ⁿ` makes `[r]−Fr` vanish on all `4ⁿ` geometric torsion points.
A positive Kummer degree `d = r²−tr+q` would give `4ⁿ ≤ 2d`, whereas
`|r| ≤ 2ⁿ/2` gives `2d < 4ⁿ` for large `n`. For the resulting integer
root, nonnegativity at `r±1` and the oddness of `q` give `t = 2r`,
`q = r²`. -/

@[expose] public noncomputable section
open scoped Classical WeierstrassCurve
open WeierstrassCurve Module
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticKummerGeneric
open DimensionGrowth.EllipticKummerTransfer
open DimensionGrowth.EllipticKummerKernel
namespace DimensionGrowth.EllipticArtinSchreier

variable {k E : Type} [Field k] [Fintype k] [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
  [IsAlgClosed E] [DecidableEq E] [NeZero (2:F k)]

omit [IsAlgClosed E] [DecidableEq E] [NeZero (2:F k)] in
private theorem arithmetic_fr_hom :
    (arithmeticFrobenius k E).toAlgHom = FiniteField.frobeniusAlgHom k E :=
  AlgHom.ext fun x ↦ by simp [arithmeticFrobenius]

/-- The quadratic endomorphism relation on the actual integral Tate module. -/
theorem tate_characteristic (a b c : k) [(curve a b c).IsElliptic] (odd : ringChar k ≠ 2) :
    let W := curve a b c
    let A := pointTateAction W (arithmeticFrobenius k E)
    let q : ℤ := Fintype.card k
    A*A-(q+1-W.pointCount) • A+q • 1=0 := by
  intro W A q
  apply LinearMap.ext
  intro t
  apply Subtype.ext
  funext n
  apply Subtype.ext
  let P := (t.val n).val
  let π := Affine.Point.map (W':=W) (arithmeticFrobenius k E).toAlgHom
  change π (π P) - (q+1-W.pointCount) • π P + q • P = 0
  simpa only [π,arithmetic_fr_hom,characteristic,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.comp_apply,AddMonoidHom.smul_apply,AddMonoidHom.id_apply] using
    (show characteristic W E P=0 from characteristic_geometric a b c odd P)

omit [Fintype k] [Algebra.IsAlgebraic k E] [IsAlgClosed E] [NeZero (2:F k)] in
private theorem card_levels (W : WeierstrassCurve k) (C : CompatibleTateBases (W⁄E).toAffine.Point) (n : ℕ) :
    Nat.card (TwoLevel (W⁄E).toAffine.Point n) = 4^n := by
  rw [Nat.card_congr (C.level n).equivFun.toEquiv,Nat.card_fun,Nat.card_zmod,Nat.card_fin,←pow_mul]
  rw [Nat.mul_comm,pow_mul]
  norm_num

omit [IsAlgClosed E] [NeZero (2:F k)] in
private theorem scalar_on_level (W : WeierstrassCurve k) (C : CompatibleTateBases (W⁄E).toAffine.Point)
    (s₀ : ℤ_[2]) (scalar : pointTateAction W (arithmeticFrobenius k E) = s₀ • LinearMap.id)
    (n : ℕ) (P : TwoLevel (W⁄E).toAffine.Point n) :
    torsionLevelAction W n (arithmeticFrobenius k E) P = (PadicInt.toZModPow n s₀) • P := by
  let B := C.level n
  have eq := reduce_tate_matrix W (arithmeticFrobenius k E) n C.integral B (C.project n)
  rw [scalar,map_smul,LinearMap.toMatrix_id] at eq
  have level : torsionLevelAction W n (arithmeticFrobenius k E) = PadicInt.toZModPow n s₀ • LinearMap.id := by
    apply (LinearMap.toMatrix B B).injective
    rw [map_smul,LinearMap.toMatrix_id,←eq]
    ext i j
    by_cases h : i=j
    · subst j; simp
    · simp [h]
  exact congrArg (fun f : Module.End (ZMod (2^n)) _ ↦ f P) level

private theorem degree_bound_at_scalar (a b c : k) [(curve a b c).IsElliptic]
    (C : CompatibleTateBases ((curve a b c)⁄E).toAffine.Point)
    (s₀ : ℤ_[2]) (scalar : pointTateAction (curve a b c) (arithmeticFrobenius k E) = s₀ • LinearMap.id)
    (n : ℕ) :
    let r := (PadicInt.toZModPow n s₀).valMinAbs
    let η := genericPoint a b c
    let d := degree (genericCubic a b c) (curve a b c)
      (r • η - frobenius (genericCubic a b c) (curve a b c) η)
    0 < d → 4^n ≤ 2*d := by
  intro r η d pos
  let W := curve a b c
  let A := (W⁄E).toAffine.Point
  let T := TwoLevel A n
  have count : Nat.card T =4^n := card_levels W C n
  let _ : Finite T := Nat.finite_of_card_ne_zero (count.trans_ne (by positivity))
  let _ : Fintype T := Fintype.ofFinite T
  let g : T ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
  let S := Finset.univ.map g
  have size : S.card=4^n := by simpa [S,←Nat.card_eq_fintype_card] using count
  have ker (P : A) (hP : P ∈ S) : integerMinus W r E P=0 := by
    obtain ⟨U,_,rfl⟩ := Finset.mem_map.mp hP
    have eq := scalar_on_level W C s₀ scalar n U
    have rhs : (PadicInt.toZModPow n s₀) • U = r • U := by
      rw [←Int.cast_smul_eq_zsmul (ZMod (2^n)) r U]
      simp [r,ZMod.coe_valMinAbs]
    rw [rhs] at eq
    have ev := congrArg (fun x : T ↦ x.val) eq
    change Affine.Point.map (W':=W) (arithmeticFrobenius k E).toAlgHom U.val = r • U.val at ev
    rw [arithmetic_fr_hom] at ev
    exact sub_eq_zero.mpr ev.symm
  exact size ▸ kernel_finset_bound a b c r S ker pos

private theorem small_representative (a q : ℤ) (s₀ : ℤ_[2]) : ∃ n : ℕ,
    let r := (PadicInt.toZModPow n s₀).valMinAbs
    2*(r^2-a*r+q)<(4:ℤ)^n := by
  let n := 4*(a.natAbs+q.natAbs+1)
  let t : ℤ := (2:ℤ)^n
  let r := (PadicInt.toZModPow n s₀).valMinAbs
  have wide : 4*(|a|+|q|+1)<t := by
    change 4*(|a|+|q|+1)<(2:ℤ)^n
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs]
    exact_mod_cast n.lt_two_pow_self
  have ht : 1 ≤ t := by linarith [abs_nonneg a,abs_nonneg q]
  have pos : 0<t := by omega
  have near := (PadicInt.toZModPow n s₀).valMinAbs_mem_Ioc
  change -(↑(2^n:ℕ):ℤ) < r*2 ∧ r*2 ≤ ↑(2^n:ℕ) at near
  push_cast at near
  change -t < r*2 ∧ r*2 ≤ t at near
  have square : 4*r^2 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr near.2) (show 0≤t+2*r by omega)]
  have cross : -2*a*r ≤ |a| * t := by
    by_cases pa : 0≤a
    · rw [abs_of_nonneg pa]
      nlinarith [mul_nonneg pa (show 0≤t+2*r by omega)]
    · rw [abs_of_neg (lt_of_not_ge pa)]
      nlinarith [mul_nonneg (neg_nonneg.mpr (le_of_not_ge pa)) (sub_nonneg.mpr near.2)]
  have gap := mul_pos (sub_pos.mpr wide) pos
  have cq := mul_nonneg (abs_nonneg q) (sub_nonneg.mpr ht)
  have ca := mul_nonneg (abs_nonneg a) pos.le
  have four : (4:ℤ)^n=t^2 := by
    change (4:ℤ)^n=((2:ℤ)^n)^2
    calc
      (4:ℤ)^n = ((2:ℤ)^2)^n := rfl
      _ = ((2:ℤ)^n)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 2 n]
  refine ⟨n,?_⟩
  change 2*(r^2-a*r+q)<(4:ℤ)^n
  rw [four]
  nlinarith [le_abs_self q]

private theorem double_root_of_degree_zero (a q r : ℤ) (odd : q%2=1)
    (nonneg : ∀ s : ℤ, 0 ≤ s^2-a*s+q) (root : r^2-a*r+q=0) :
    a=2*r ∧ q=r^2 := by
  have lo : 2*r-1≤a := by nlinarith [nonneg (r-1)]
  have hi : a≤2*r+1 := by nlinarith [nonneg (r+1)]
  have eq : a=2*r := by
    by_contra ne
    rcases (show a=2*r-1 ∨ a=2*r+1 by omega) with case₁ | case₂
    · have prod : q=r*(r-1) := by rw [case₁] at root; linear_combination root
      obtain ⟨t,ht⟩ := r.even_mul_pred_self
      omega
    · have prod : q=r*(r+1) := by rw [case₂] at root; linear_combination root
      obtain ⟨t,ht⟩ := r.even_mul_succ_self
      omega
  exact ⟨eq,by rw [eq] at root; linear_combination root⟩

private theorem scalar_double_root (a b c : k) [(curve a b c).IsElliptic] (odd : ringChar k ≠ 2)
    (C : CompatibleTateBases ((curve a b c)⁄E).toAffine.Point)
    (s₀ : ℤ_[2]) (scalar : pointTateAction (curve a b c) (arithmeticFrobenius k E) = s₀ • LinearMap.id) :
    ∃ r : ℤ, (curve a b c).frobeniusTrace=2*r ∧ (Fintype.card k:ℤ)=r^2 := by
  let W := curve a b c
  let q : ℤ := Fintype.card k
  let t := W.frobeniusTrace
  let η := genericPoint a b c
  let d (s : ℤ) := degree (genericCubic a b c) W (s • η - frobenius (genericCubic a b c) W η)
  have val (s : ℤ) : (d s:ℤ)=s^2-t*s+q := by
    simpa [d,t,q,W,frobeniusTrace_def,Nat.card_eq_fintype_card] using degree_zsmul_sub_frobenius a b c odd s
  obtain ⟨n,h⟩ := small_representative t q s₀
  let r := (PadicInt.toZModPow n s₀).valMinAbs
  have root : d r=0 := by
    by_contra nr
    have big : 4^n≤2*d r := degree_bound_at_scalar a b c C s₀ scalar n (Nat.pos_of_ne_zero nr)
    have big' : (4:ℤ)^n≤2*(d r:ℤ) := by exact_mod_cast big
    rw [val] at big'
    exact (not_lt_of_ge big') h
  have oddq : q%2=1 := by dsimp only [q]; exact_mod_cast FiniteField.odd_card_of_char_ne_two odd
  exact ⟨r,double_root_of_degree_zero t q r oddq
    (fun s ↦ (val s) ▸ Int.natCast_nonneg _) ((val r).symm.trans (by simp [root]))⟩

private theorem trace_or_scalar {R : Type*} [CommRing R] [IsDomain R]
    (B : Matrix (Fin 2) (Fin 2) R) (t q : R) (rel : B*B-t • B+q • 1=0) :
    B.trace=t ∨ ∃ s : R, B=s • 1 ∧ s^2-t*s+q=0 := by
  by_cases same : B.trace=t
  · exact Or.inl same
  right
  have nz : B 0 0+B 1 1-t≠0 := sub_ne_zero.mpr (by simpa [Matrix.trace_fin_two] using same)
  have entry (i j : Fin 2) := congrFun (congrFun rel i) j
  have e00 := entry 0 0
  have e01 := entry 0 1
  have e10 := entry 1 0
  have e11 := entry 1 1
  simp [Matrix.mul_apply,Fin.sum_univ_two] at e00 e01 e10 e11
  have h01 : B 0 1=0 := (mul_eq_zero.mp
    (show (B 0 0+B 1 1-t)*B 0 1=0 by linear_combination e01)).resolve_left nz
  have h10 : B 1 0=0 := (mul_eq_zero.mp
    (show (B 0 0+B 1 1-t)*B 1 0=0 by linear_combination e10)).resolve_left nz
  have de : B 0 0=B 1 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (B 0 0+B 1 1-t)*(B 0 0-B 1 1)=0 by linear_combination e00-e11)).resolve_left nz)
  refine ⟨B 0 0,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h01,h10,de]
  · rw [h01] at e00
    linear_combination e00

private theorem matrix_quadratic {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Basis (Fin 2) R V) (A : Module.End R V) (t q : ℤ) (rel : A*A-t • A+q • 1=0) :
    let B := LinearMap.toMatrix b b A
    B*B-(t:R) • B+(q:R) • 1=0 := by
  intro B
  let f := (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom
  have h := congrArg f rel
  change f (A*A-t • A+q • 1)=f 0 at h
  rw [map_add,map_sub,map_mul,map_zsmul,map_zsmul,map_one,map_zero] at h
  rw [Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
  exact h

/-- The integral trace and determinant of arithmetic Frobenius,
including the scalar action. -/
theorem integral_matrix_trace_det (a b c : k) [(curve a b c).IsElliptic]
    (odd : ringChar k ≠ 2) (C : CompatibleTateBases ((curve a b c)⁄E).toAffine.Point) :
    let W := curve a b c
    let B := LinearMap.toMatrix C.integral C.integral (pointTateAction W (arithmeticFrobenius k E))
    B.trace=(W.frobeniusTrace:ℤ_[2]) ∧ B.det=(Fintype.card k:ℤ_[2]) := by
  intro W B
  let A := pointTateAction W (arithmeticFrobenius k E)
  let t := W.frobeniusTrace
  let q : ℤ := Fintype.card k
  have rel : B*B-(t:ℤ_[2]) • B+(q:ℤ_[2]) • 1=0 := by
    have id : t=q+1-W.pointCount := by simp only [t,q,frobeniusTrace_def,Nat.card_eq_fintype_card]
    rw [id]
    exact matrix_quadratic C.integral A _ _ (tate_characteristic (E:=E) a b c odd)
  have tr : B.trace=(t:ℤ_[2]) := by
    obtain yep | ⟨s,hs,root⟩ := trace_or_scalar B (t:ℤ_[2]) (q:ℤ_[2]) rel
    · exact yep
    have sc : A=s • LinearMap.id := by
      apply (LinearMap.toMatrix C.integral C.integral).injective
      rw [map_smul,LinearMap.toMatrix_id]
      exact hs
    obtain ⟨r,hr,hq⟩ := scalar_double_root a b c odd C s sc
    change t=2*r at hr
    change q=r^2 at hq
    rw [hr,hq] at root
    push_cast at root
    have diff : s-(r:ℤ_[2])=0 := (sq_eq_zero_iff.mp (show (s-(r:ℤ_[2]))^2=0 by linear_combination root))
    rw [hs,sub_eq_zero.mp diff,hr,Matrix.trace_fin_two]
    simp
    ring
  refine ⟨tr,?_⟩
  have entry := congrFun (congrFun rel 0) 0
  rw [Matrix.trace_fin_two] at tr
  simp [Matrix.mul_apply,Fin.sum_univ_two] at entry
  change B.det=(q:ℤ_[2])
  rw [Matrix.det_fin_two]
  linear_combination -entry + B 0 0 * tr

/-- The torsion determinants at all levels of every normalized smooth
fibre over an odd finite field. -/
private theorem level_determinants_of_algClosed (W : WeierstrassCurve k) [W.IsElliptic]
    (normal : W.a₁ = 0 ∧ W.a₃ = 0) (odd : ringChar k ≠ 2) (n : ℕ) :
    let F := torsionLevelAction W n (arithmeticFrobenius k E)
    LinearMap.det F = (Fintype.card k : ZMod (2^n)) ∧
      LinearMap.det (1-F) = (W.pointCount : ZMod (2^n)) := by
  have _ : NeZero (2:E) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k E)).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨a,b,c,eq⟩ : ∃ a b c, W=curve a b c := ⟨W.a₂,W.a₄,W.a₆,by
    ext <;> first | rfl | simp [curve,normal.1,normal.2]⟩
  subst W
  let W := curve a b c
  obtain ⟨C⟩ := baseChange_compatibleBases (E:=E) W ⟨rfl,rfl⟩
  let A := pointTateAction W (arithmeticFrobenius k E)
  let B := LinearMap.toMatrix C.integral C.integral A
  let ρ := PadicInt.toZModPow (p:=2) n
  have red := reduce_tate_matrix W (arithmeticFrobenius k E) n C.integral (C.level n) (C.project n)
  obtain ⟨tr,det⟩ := integral_matrix_trace_det a b c odd C
  change B.trace=(W.frobeniusTrace:ℤ_[2]) at tr
  change B.det=(Fintype.card k:ℤ_[2]) at det
  have oneSub : (1-B).det=(W.pointCount:ℤ_[2]) := by
    have known : B.trace=1+B.det-(1-B).det := by
      simp [Matrix.trace_fin_two,Matrix.det_fin_two]
      ring
    rw [tr,det,frobeniusTrace_def,Nat.card_eq_fintype_card] at known
    push_cast at known
    linear_combination known
  let F := torsionLevelAction W n (arithmeticFrobenius k E)
  change ρ.mapMatrix B=LinearMap.toMatrix (C.level n) (C.level n) F at red
  change LinearMap.det F = _ ∧ LinearMap.det (1-F) = _
  rw [←LinearMap.det_toMatrix (C.level n) F,←LinearMap.det_toMatrix (C.level n) (1-F),map_sub,
    LinearMap.toMatrix_one,←red,←map_one ρ.mapMatrix,←map_sub]
  exact ⟨(ρ.map_det B).symm.trans (by rw [det,map_natCast]),
    (ρ.map_det (1-B)).symm.trans (by rw [oneSub,map_natCast])⟩

end DimensionGrowth.EllipticArtinSchreier

namespace DimensionGrowth.EllipticArtinSchreier

variable {k E : Type} [Field k] [Fintype k] [Field E] [Algebra k E]
  [Algebra.IsAlgebraic k E] [IsSepClosed E] [DecidableEq E]

/-- The actual determinant on every geometric torsion layer of a
normalized smooth fibre, over a separably closed algebraic extension. -/
theorem normalized_level_determinants (W : WeierstrassCurve k) [W.IsElliptic]
    (normal : W.a₁=0 ∧ W.a₃=0) (odd : ringChar k ≠ 2) (n : ℕ) :
    let F := torsionLevelAction W n (arithmeticFrobenius k E)
    LinearMap.det F = (Fintype.card k : ZMod (2^n)) ∧
      LinearMap.det (1-F) = (W.pointCount : ZMod (2^n)) := by
  let _ : PerfectField E := Algebra.IsAlgebraic.perfectField k
  have _ : NeZero (2:F k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (F k))).mpr (Ring.two_ne_zero odd)⟩
  exact level_determinants_of_algClosed W normal odd n

theorem higherFrobeniusDeterminants_proved (W : WeierstrassCurve k) [W.IsElliptic]
    (normal : W.a₁=0 ∧ W.a₃=0) (odd : ringChar k ≠ 2) :
    higherFrobeniusDeterminants W E :=
  fun n _ ↦ normalized_level_determinants W normal odd n

/-- The exact geometric Frobenius trace of the dual of the actual
two-adic Tate module after extension of coefficients. -/
theorem normalized_fibreTrace (W : WeierstrassCurve k) [W.IsElliptic]
    (normal : W.a₁=0 ∧ W.a₃=0) (odd : ringChar k ≠ 2) :
    LinearMap.trace Coeff _ ((extendIntegral (pointTateAction W)).dual (arithmeticFrobenius k E)⁻¹) =
      (W.frobeniusTrace:Coeff) := by
  have _ : NeZero (2:E) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k E)).mpr (Ring.two_ne_zero odd)⟩
  exact normalized_fibreTrace_of_higherDeterminants W normal odd (higherFrobeniusDeterminants_proved W normal odd)

theorem twisted_fibreTrace {k₀ : Type} [Field k₀] [Fintype k₀]
    [Algebra k₀ k] [Algebra k₀ E] [IsScalarTower k₀ k E]
    (W : WeierstrassCurve k) [W.IsElliptic] (normal : W.a₁=0 ∧ W.a₃=0) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k₀ ℂ) {r : k} {z : E}
    (root : z^Fintype.card k₀-z=algebraMap k E r) :
    let χ := ArtinSchreierTwist.character (twoAdicLift ι ψ) root
    let ρ := (extendIntegral (pointTateAction W)).dual
    ι (LinearMap.trace Coeff _ (coefficientTwist ρ χ (arithmeticFrobenius k E)⁻¹)) =
      ψ (Algebra.trace k₀ k r) * (W.frobeniusTrace:ℂ) := by
  have _ : NeZero (2:E) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k E)).mpr (Ring.two_ne_zero odd)⟩
  exact twisted_fibreTrace_of_higherDeterminants W normal odd ι ψ root (higherFrobeniusDeterminants_proved W normal odd)

end DimensionGrowth.EllipticArtinSchreier
