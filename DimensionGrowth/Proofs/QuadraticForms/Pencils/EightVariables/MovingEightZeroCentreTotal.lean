/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre

/-! The sum over all nonzero `U` at `T = 0` in the moving-pencil count in eight effective
variables. Both endpoint opens are evaluated before summing in the ratio and the three remaining
coordinates. The last output frequency fixes the only possible `U`. -/

@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingEightZeroCentre
variable {k : Type} [Field k]

def endpointOpen (P : Pencil k 2) (H : Poly k 2) (t : Vec k 2) (x : k) : Prop :=
  x ≠ 0 ∧ eval t H ≠ 0 ∧ (P.matrix t).det ≠ 0

private theorem scaledOpen (P : Pencil k 2) (H : Poly k 2) (hom : H.IsHomogeneous 2)
    (p : Vec k 2) (x a : k) (ha : a ≠ 0) :
    endpointOpen P H (a • p) x ↔ x ≠ 0 ∧ eval p H ≠ 0 ∧ (P.matrix p).det ≠ 0 := by
  have mat : P.matrix (a • p) = a • P.matrix p := by
    ext i j
    simp only [Pencil.matrix,Pi.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.smul_apply]
    ring
  simp [endpointOpen,hom.eval_smul,mat,ha]

/-- The original open conditions at both translated arguments reduce to a
single binary direction test and two punctures in the scalar coordinate. -/
theorem endpointOpen_zeroCentre (P : Pencil k 2) (H : Poly k 2) (hom : H.IsHomogeneous 2)
    (p : Vec k 2) (w x r : k) (nr : r ≠ 0) (one : r ≠ 1) :
    (endpointOpen P H ((-r) • p) (x-r*w) ∧ endpointOpen P H ((1-r) • p) (x+(1-r)*w)) ↔
    (eval p H ≠ 0 ∧ (P.matrix p).det ≠ 0) ∧ (x ≠ r*w ∧ x ≠ (r-1)*w) := by
  rw [scaledOpen P H hom _ _ _ (neg_ne_zero.mpr nr),scaledOpen P H hom _ _ _ (sub_ne_zero.mpr one.symm)]
  have last : x+(1-r)*w = 0 ↔ x=(r-1)*w := by constructor <;> intro e <;> linear_combination e
  rw [sub_ne_zero]
  have lastNe : x+(1-r)*w ≠ 0 ↔ x ≠ (r-1)*w := not_congr last
  tauto

variable [Fintype k]

/-- After summation in the three free coordinates, keep their original three
equations, the two translated opens, and the additive phase on `X,Z,ρ`. -/
def maskedScalar (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) (U : k) : ℂ :=
  let W i := eval h (weights P b H i)
  let p : Vec k 2 := ![h 3,h 4]
  let Cx : Vec k 2 := ![l 6+U*W 6,l 7+U*W 7]
  if U ≠ 0 ∧ l 0 = -U*W 0 ∧ l 1 = -U*W 1 ∧ l 2 = -U*W 2 then
    (Fintype.card k:ℂ) * ∑ r : k, if r ≠ 0 ∧ r ≠ 1 then
      ∑ x : k, if endpointOpen P H ((-r) • p) (x-r*h 5) ∧ endpointOpen P H ((1-r) • p) (x+(1-r)*h 5) then
        ∑ z : Vec k 2, ψ (dot Cx z + (l 5+U*W 5)*x + U*eval h F - r*(2*U*eval h F+dot l h))
      else 0 else 0 else 0

def maskedTotal (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) : ℂ := ∑ U : k, maskedScalar ψ F P b H h l U

/-- The true open either excludes the entire zero-centre fibre or leaves
exactly the two punctures used in `contribution`. -/
theorem maskedScalar_eq (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (hom : H.IsHomogeneous 2) (h l : Vec k 8) (U : k) :
    maskedScalar ψ F P b H h l U = if U ≠ 0 ∧ eval ![h 3,h 4] H ≠ 0 ∧ (P.matrix ![h 3,h 4]).det ≠ 0 then
      contribution ψ F P b H h l U else 0 := by
  classical
  let p : Vec k 2 := ![h 3,h 4]
  let W i := eval h (weights P b H i)
  let ok := l 0 = -U*W 0 ∧ l 1 = -U*W 1 ∧ l 2 = -U*W 2
  let good := eval p H ≠ 0 ∧ (P.matrix p).det ≠ 0
  by_cases nu : U ≠ 0
  swap
  · simp [maskedScalar,nu]
  by_cases live : ok
  swap
  · have z : maskedScalar ψ F P b H h l U = 0 := by unfold maskedScalar; exact ite_eq_right (fun h ↦ live h.2)
    have c : contribution ψ F P b H h l U = 0 := by unfold contribution; exact ite_eq_right live
    simp [z,c]
  let A := l 5+U*W 5
  let R := 2*U*eval h F+dot l h
  let Cx : Vec k 2 := ![l 6+U*W 6,l 7+U*W 7]
  let V := U*eval h F
  unfold maskedScalar
  rw [ite_eq_left (And.intro nu live)]
  change _ = if U ≠ 0 ∧ good then _ else _
  by_cases g : good
  swap
  · rw [ite_eq_right (fun h ↦ g h.2)]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro r _
    split_ifs with hr
    · apply sum_eq_zero
      intro x _
      exact ite_eq_right (fun e ↦ g ((endpointOpen_zeroCentre P H hom p (h 5) x r hr.1 hr.2).mp e).1)
    · rfl
  rw [ite_eq_left ⟨nu,g⟩,contribution,ite_eq_left live,ratioCoordinate]
  change (Fintype.card k:ℂ)*_ = ((Fintype.card k:ℂ)*ψ V*(∑ z,ψ (dot Cx z)))*_
  rw [mul_assoc (Fintype.card k:ℂ) (ψ V) (∑ z,ψ (dot Cx z)),mul_assoc (Fintype.card k:ℂ)]
  congr 1
  conv_rhs => rw [Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  by_cases hr : r ≠ 0 ∧ r ≠ 1
  swap
  · rw [ite_eq_right hr,ite_eq_right hr,mul_zero]
  rw [ite_eq_left hr,ite_eq_left hr,mul_sum]
  apply sum_congr rfl
  intro x _
  have tests := endpointOpen_zeroCentre P H hom p (h 5) x r hr.1 hr.2
  by_cases mask : x ≠ r*h 5 ∧ x ≠ (r-1)*h 5
  swap
  · rw [ite_eq_right (fun ok ↦ mask (tests.mp ok).2),ite_eq_right mask,mul_zero]
  rw [ite_eq_left (tests.mpr ⟨g,mask⟩),ite_eq_left mask,mul_sum,sum_mul]
  apply sum_congr rfl
  intro z _
  change ψ (dot Cx z + A*x+V-r*R) = ψ V*ψ (dot Cx z)*ψ (A*x-R*r)
  rw [←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul]
  congr 1; ring

/-- Both bounds persist after summing over all `U`; the last output on the
actual two-endpoint open admits at most one nonzero contribution. -/
theorem maskedTotal_rows (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hom : H.IsHomogeneous 2) (h l : Vec k 8) :
    ‖maskedTotal ψ F P b H h l‖ ≤ residueSize k^5 ∧
    (Fin.append h l ∉ exceptional F P b H → ‖maskedTotal ψ F P b H h l‖ ≤ 2*residueSize k^4) := by
  classical
  let term := maskedScalar ψ F P b H h l
  by_cases live : ∃ U, term U ≠ 0
  swap
  · push Not at live
    have z : maskedTotal ψ F P b H h l = 0 := sum_eq_zero (fun U _ ↦ live U)
    simp [z,residueSize]
  have data (U : k) (nz : term U ≠ 0) : eval ![h 3,h 4] H ≠ 0 ∧
      l 2 = -U*eval h (weights P b H 2) ∧ term U = contribution ψ F P b H h l U := by
    have eqn := maskedScalar_eq ψ F P b H hom h l U
    change term U = _ at eqn
    split_ifs at eqn with keep
    · refine ⟨keep.2.1,?_,eqn⟩
      by_contra fail
      apply nz
      rw [eqn,contribution,ite_eq_right (fun h ↦ fail h.2.2)]
    · exact False.elim (nz eqn)
  obtain ⟨U,active⟩ := live
  have only (V : k) (_ : V ∈ univ) (neq : V ≠ U) : term V = 0 := by
    by_contra nz
    exact neq (uniqueScalar P b H h l (data U active).1 (data V nz).2.1 (data U active).2.1)
  have total : maskedTotal ψ F P b H h l = contribution ψ F P b H h l U :=
    (sum_eq_single U only (fun no ↦ False.elim (no (mem_univ U)))).trans (data U active).2.2
  rw [total]
  exact contribution_rows ψ nt F P b H h l U

open MovingEightPair Matrix

def zeroTail (x : k) (z : Vec k 2) : Vec k 5 := ![0,0,x,z 0,z 1]

omit [Field k] [Fintype k] in
private theorem append_eight (c : Vec k 3) (Y : Vec k 5) :
    Fin.append c Y = ![c 0,c 1,c 2,Y 0,Y 1,Y 2,Y 3,Y 4] := by
  funext i
  cases i using Fin.addCases (m:=3) (n:=5) with
  | left i => rw [Fin.append_left]; fin_cases i <;> rfl
  | right i => rw [Fin.append_right]; fin_cases i <;> rfl

omit [Fintype k] in
private theorem atZero (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (x : k) (z : Vec k 2) :
    output b H (zeroTail x z) = 0 ∧ remainder P (zeroTail x z) = 0 := by
  have norm : normal (zeroTail x z) = 0 := by funext i; fin_cases i <;> rfl
  have bz (i) : eval (0 : Vec k 2) (b i)=0 := by simpa using (hb i).eval_smul (0:k) 0
  have H0 : eval (0 : Vec k 2) H=0 := by simpa using hH.eval_smul (0:k) 0
  have B0 (i) : eval (0 : Vec k 2) (P.b i)=0 := by simpa using (P.bquad i).eval_smul (0:k) 0
  have C0 : eval (0 : Vec k 2) P.C=0 := by simpa using P.cubic.eval_smul (0:k) 0
  constructor
  · simp only [output,norm,bz,H0]
    funext i; fin_cases i <;> simp [zeroTail]
  · simp only [remainder,norm,B0,C0]
    simp [Pencil.matrix,quad,dot]

omit [Fintype k] in
/-- The three output equations at the zero centre in the adapted frame. -/
theorem compatible_zeroTail (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (h l : Vec k 8) (U r x : k) (z : Vec k 2) :
    compatible b H h l U r (zeroTail x z) ↔
      l 0 = -U*eval h (weights P b H 0) ∧ l 1 = -U*eval h (weights P b H 1) ∧
      l 2 = -U*eval h (weights P b H 2) := by
  rw [compatible,(atZero P b H hb hH x z).1,smul_zero,zero_add]
  have norm : normal (back (m:=3) h) = ![h 3,h 4] := by funext i; fin_cases i <;> rfl
  have vars : h ∘ (![3,4] : Fin 2 → Fin 8) = ![h 3,h 4] := by funext i; fin_cases i <;> rfl
  have form (i : Fin 3) : output b H (back (m:=3) h) i = eval h (weights P b H (i.castAdd 5)) := by
    fin_cases i <;> simp [weights,eval_rename,vars,output,norm,back]
  constructor
  · intro eqn
    have row (i : Fin 3) : l (i.castAdd 5) = -U*eval h (weights P b H (i.castAdd 5)) := by
      have eq := congrFun eqn i
      change U*output b H (back (m:=3) h) i = -l (i.castAdd 5) at eq
      rw [form] at eq
      linear_combination eq
    exact ⟨row 0,row 1,row 2⟩
  · rintro ⟨a,b',c⟩
    funext i
    change U*output b H (back (m:=3) h) i = -l (i.castAdd 5)
    rw [form]
    fin_cases i
    · change U*eval h (weights P b H 0) = -l 0; rw [a]; ring
    · change U*eval h (weights P b H 1) = -l 1; rw [b']; ring
    · change U*eval h (weights P b H 2) = -l 2; rw [c]; ring

variable [NeZero (2:k)] [NeZero (3:k)]

omit [Fintype k] in
/-- Evaluate the actual gradient on `(0,0,0,0,0,X,Z₁,Z₂)` by the symmetric
difference of the given cubic; only its values in the adapted frame are used. -/
theorem gradient_zeroTail {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ (a : Vec k 3) (y : Vec k 5), eval (Fin.append a y) F = dot a (output b H y)+remainder P y)
    (h : Vec k 8) (x : k) (z : Vec k 2) :
    dot (Fin.append (0 : Vec k 3) (zeroTail x z)) (gradientAt F h) =
      eval h (weights P b H 5)*x + eval h (weights P b H 6)*z 0 + eval h (weights P b H 7)*z 1 := by
  let c : Vec k 3 := ![h 0,h 1,h 2]
  let y := Fin.append (0 : Vec k 3) (zeroTail x z)
  let up : Vec k 5 := ![h 3,h 4,h 5+x,h 6+z 0,h 7+z 1]
  let down : Vec k 5 := ![h 3,h 4,h 5-x,h 6-z 0,h 7-z 1]
  have plus : h+y=Fin.append c up := by funext i; fin_cases i <;> simp [y,c,up,zeroTail,append_eight]
  have minus : h-y=Fin.append c down := by funext i; fin_cases i <;> simp [y,c,down,zeroTail,append_eight]
  have zero : eval y F = 0 := by
    rw [show y = Fin.append 0 (zeroTail x z) from rfl,model,(atZero P b H hb hH x z).2]
    simp [dot]
  have diff := cubic_direction_difference hom h y
  rw [plus,minus,model,model,zero,zero_add] at diff
  change dot y (gradientAt F h) = _
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  rw [←diff]
  have vars : h ∘ (![3,4] : Fin 2 → Fin 8) = ![h 3,h 4] := by funext i; fin_cases i <;> rfl
  have sym₀ := P.sym₀.apply (0 : Fin 2) 1
  have sym₁ := P.sym₁.apply (0 : Fin 2) 1
  simp [c,up,down,output,normal,remainder,quad,dot,mulVec,dotProduct,Pencil.matrix,Fin.sum_univ_two,
    Fin.sum_univ_three,weights,eval_rename,vars,sym₀,sym₁]
  ring

omit [Fintype k] in
/-- The full centre phase specializes to the open zero-centre sum in the
same eight coordinates, including its ratio character. -/
theorem phase_zeroTail {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ (a : Vec k 3) (y : Vec k 5), eval (Fin.append a y) F = dot a (output b H y)+remainder P y)
    (h l : Vec k 8) (U r x : k) (z : Vec k 2) :
    phase F P h l U r (zeroTail x z) =
      dot ![l 6+U*eval h (weights P b H 6),l 7+U*eval h (weights P b H 7)] z +
        (l 5+U*eval h (weights P b H 5))*x + U*eval h F-r*(2*U*eval h F+dot l h) := by
  let y := Fin.append (0 : Vec k 3) (zeroTail x z)
  have freq : dot l y = l 5*x + l 6*z 0 + l 7*z 1 := by
    change l ⬝ᵥ y = _
    simp [y,zeroTail,dotProduct,Fin.sum_univ_succ,append_eight]
    ring
  have linear : dot (l+U • gradientAt F h) y = dot l y + U*dot y (gradientAt F h) := by
    change (l+U • gradientAt F h) ⬝ᵥ y = l ⬝ᵥ y + U*(y ⬝ᵥ gradientAt F h)
    rw [add_dotProduct,smul_dotProduct,dotProduct_comm y]; rfl
  rw [phase,(atZero P b H hb hH x z).2,mul_zero,zero_add,linear,freq,gradient_zeroTail hom P b H hb hH model]
  simp [dot,Fin.sum_univ_two]; ring

omit [NeZero (2:k)] [NeZero (3:k)] in
private theorem zeroTail_sum (f : Vec k 5 → ℂ) :
    (∑ y : Vec k 5, if normal y=0 then f y else 0) = ∑ x : k, ∑ z : Vec k 2, f (zeroTail x z) := by
  let e := Fin.appendEquiv (α:=k) 2 3
  have head (t : Vec k 2) (Y : Vec k 3) : normal (e (t,Y))=t := by
    funext i
    fin_cases i
    · exact Fin.append_left t Y (0 : Fin 2)
    · exact Fin.append_left t Y (1 : Fin 2)
  rw [←e.sum_comp (fun y ↦ if normal y=0 then f y else 0),Fintype.sum_prod_type]
  simp only [head]
  have slice (t : Vec k 2) : (∑ Y : Vec k 3, if t=0 then f (e (t,Y)) else 0) =
      if t=0 then ∑ Y : Vec k 3, f (e (0,Y)) else 0 := by by_cases h : t=0 <;> simp [h]
  simp_rw [slice]
  rw [Finset.sum_ite_eq',ite_eq_left (mem_univ _),←(Fin.consEquiv (fun _ : Fin 3 ↦ k)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro z _
  congr 1
  change Fin.append (0 : Vec k 2) (Fin.cons x z) = zeroTail x z
  funext i
  cases i using Fin.addCases (m:=2) (n:=3) with
  | left i => rw [Fin.append_left]; fin_cases i <;> rfl
  | right i => rw [Fin.append_right]; fin_cases i <;> rfl

omit [Fintype k] [NeZero (2:k)] [NeZero (3:k)] in
private theorem onOpen_zeroTail (P : Pencil k 2) (H : Poly k 2) (h : Vec k 8) (r x : k) (z : Vec k 2) :
    (onOpen P H (zeroTail x z-r • back (m:=3) h) ∧ onOpen P H (zeroTail x z+(1-r) • back (m:=3) h)) ↔
    (endpointOpen P H ((-r) • ![h 3,h 4]) (x-r*h 5) ∧
      endpointOpen P H ((1-r) • ![h 3,h 4]) (x+(1-r)*h 5)) := by
  have neg : normal (zeroTail x z - r • back (m:=3) h) = (-r) • ![h 3,h 4] := by
    funext i; fin_cases i <;> simp [normal,zeroTail,back]
  have pos : normal (zeroTail x z + (1-r) • back (m:=3) h) = (1-r) • ![h 3,h 4] := by
    funext i; fin_cases i <;> simp [normal,zeroTail,back]
  simp only [onOpen,endpointOpen,neg,pos]
  rfl

/-- Restriction of `MovingEightPair.original_eq_centre` to the zero normal
coordinate. The outer normalizing factor and the two scalar domains agree
with the original endpoint transform. -/
def zeroSlicedSum (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) : ℂ := (Fintype.card k:ℂ) *
      ∑ U ∈ univ.filter (fun u : k ↦ u ≠ 0), ∑ r ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5,
        if normal y = 0 then centreTerm ψ F P b H h l U r y else 0

theorem zeroSlicedSum_eq {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ (a : Vec k 3) (y : Vec k 5), eval (Fin.append a y) F = dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (h l : Vec k 8) : zeroSlicedSum ψ F P b H h l = maskedTotal ψ F P b H h l := by
  classical
  rw [zeroSlicedSum,sum_filter,Finset.mul_sum,maskedTotal]
  apply sum_congr rfl
  intro U _
  let W i := eval h (weights P b H i)
  let outputs := l 0 = -U*W 0 ∧ l 1 = -U*W 1 ∧ l 2 = -U*W 2
  by_cases nu : U≠0
  swap
  · rw [ite_eq_right nu,mul_zero,maskedScalar,ite_eq_right (fun ok ↦ nu ok.1)]
  rw [ite_eq_left nu,quadricZeroCentreRatios,sum_filter,maskedScalar]
  simp_rw [zeroTail_sum]
  by_cases live : outputs
  swap
  · rw [ite_eq_right (fun ok ↦ live ok.2)]
    apply mul_eq_zero_of_right
    apply sum_eq_zero; intro r _
    split_ifs
    · apply sum_eq_zero; intro x _
      apply sum_eq_zero; intro z _
      exact ite_eq_right fun ok ↦ live ((compatible_zeroTail P b H hb hH h l U r x z).mp ok.2)
    · rfl
  rw [ite_eq_left ⟨nu,live⟩]
  congr 1
  apply sum_congr rfl; intro r _
  split_ifs with hr
  · apply sum_congr rfl; intro x _
    have test (z : Vec k 2) := onOpen_zeroTail P H h r x z
    by_cases keep : endpointOpen P H ((-r) • ![h 3,h 4]) (x-r*h 5) ∧
      endpointOpen P H ((1-r) • ![h 3,h 4]) (x+(1-r)*h 5)
    · rw [ite_eq_left keep]
      apply sum_congr rfl; intro z _
      rw [centreTerm,ite_eq_left ⟨(test z).mpr keep,(compatible_zeroTail P b H hb hH h l U r x z).mpr live⟩,
        phase_zeroTail hom P b H hb hH model]
    · rw [ite_eq_right keep]
      apply sum_eq_zero; intro z _
      exact ite_eq_right fun ok ↦ keep ((test z).mp ok.1)
  · rfl

/-- The original zero-centre part of the full nonopposite transform has
rows `(4,0)` and `(5,6)` over the specified finite residue field. -/
theorem zeroSlicedSum_rows {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ (a : Vec k 3) (y : Vec k 5), eval (Fin.append a y) F = dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (h l : Vec k 8) :
    ‖zeroSlicedSum ψ F P b H h l‖ ≤ residueSize k^5 ∧
    (Fin.append h l ∉ exceptional F P b H → ‖zeroSlicedSum ψ F P b H h l‖ ≤ 2*residueSize k^4) := by
  rw [zeroSlicedSum_eq hom P b H hb hH model]
  exact maskedTotal_rows ψ nt F P b H hH h l

end DimensionGrowth.MovingEightZeroCentre
