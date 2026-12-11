/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisSums
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisParameters
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.NormalEndpointPairSum

/-! A rational parametrization of all points of the masked axis
fibre with nonzero decomposable output frequency, in either split
binary ruling. Both endpoint masks are retained in the exact sum. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- On either displacement axis, a rank-two matrix frequency cannot
survive the free-variable orthogonality, for any transverse frequencies. -/
theorem segreSplitAxis_rankTwo_vanish [Fintype k] {n : ℕ} (F : Poly k n)
    (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4)) (form : ∀ a x,eval (e.symm (a,x)) F=dot a (segreFourValues x))
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (swap : Bool) (Y : Vec k 2)
    (axis : (e h).2=segreAxisBlocks swap 0 Y)
    (rank : ∀ X V : Vec k 2,segreRulingTensor swap X V≠ -normalCovector e l) :
    scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l=0 := by
  let U := {u : Vec k 4 | segreFourValues u≠0}
  have orth := normalPair_sumCoordinatesOn F e U segreFourValues (fun _ ↦ (0:k))
    (fun a x ↦ (form a x).trans (add_zero _).symm) ψ nt h l
  change scalarPiece ψ F {x | (e x).2∈U} _ h l=0
  dsimp only at orth
  rw [orth]
  have no (b r : k) (x : Vec k 4) : b • segreFourValues x+r • segreFourValues (x+(e h).2)≠ -normalCovector e l := by
    obtain ⟨A,B,decomp⟩ : ∃ A B : Vec k 2,x=segreAxisBlocks swap A B := by
      cases swap
      · exact ⟨![x 0,x 1],![x 2,x 3],funext fun i ↦ by fin_cases i <;> rfl⟩
      · exact ⟨![x 2,x 3],![x 0,x 1],funext fun i ↦ by fin_cases i <;> rfl⟩
    intro eq
    apply rank A ((b+r) • B+r • Y)
    rw [←eq,axis,decomp,rulingBlocks_add,add_zero]
    cases swap <;> funext i <;> fin_cases i <;> simp [segreRulingTensor,segreAxisBlocks,segreFourValues] <;> ring
  simp only [no,and_false,ite_false,Finset.sum_const_zero,mul_zero]

omit [Field k] in
private theorem axis_blocks_injective (swap : Bool) {a b A B : Vec k 2}
    (eq : segreAxisBlocks swap a b=segreAxisBlocks swap A B) : a=A ∧ b=B := by
  constructor <;> funext i <;> cases swap <;> fin_cases i <;>
    first | exact congrFun eq 0 | exact congrFun eq 1 | exact congrFun eq 2 | exact congrFun eq 3

private theorem tensorFactors {X V a b : Vec k 2} (nx : X≠0) (nv : V≠0)
    (eq : ∀ i j, a i*b j=X i*V j) : ∃ s : k,s≠0 ∧ a=s • X ∧ b=s⁻¹ • V := by
  obtain ⟨i,xi⟩ := Function.ne_iff.mp nx
  obtain ⟨j,vj⟩ := Function.ne_iff.mp nv
  change X i≠0 at xi
  change V j≠0 at vj
  have both : a i*b j≠0 := (eq i j).trans_ne (mul_ne_zero xi vj)
  have na : a i≠0 := left_ne_zero_of_mul (show a i*b j≠0 from both)
  have nb : b j≠0 := right_ne_zero_of_mul (show a i*b j≠0 from both)
  let s := a i/X i
  refine ⟨s,div_ne_zero na xi,?_,?_⟩
  · funext l
    change a l=(a i/X i)*X l
    field_simp [xi]
    apply mul_right_cancel₀ nb
    linear_combination (X i)*eq l j-(X l)*eq i j
  · funext l
    change b l=(a i/X i)⁻¹*V l
    field_simp [na,xi]
    linear_combination eq i l

private def segreAxisData (swap : Bool) (Y X V : Vec k 2) (s z t : k) : k × k × Vec k 4 :=
  ((1-t)/(s*z),t/(s*z),segreAxisBlocks swap (s • X) (z • V-t • Y))

private def segreAxisEndpoint (swap : Bool) (Y X V : Vec k 2) (w : k × k × Vec k 4) : Prop :=
  let p := segreAxisBlocks swap 0 Y
  ((segreFourValues w.2.2≠0 ∧ segreFourValues (w.2.2+p)≠0) ∧ w.1*w.2.1*(w.1+w.2.1)≠0) ∧
    w.1 • segreFourValues w.2.2+w.2.1 • segreFourValues (w.2.2+p)=segreRulingTensor swap X V

private theorem segreAxisData_valid (swap : Bool) (Y X V : Vec k 2) (nx : X≠0) (s z t : k)
    (ns : s≠0) (h : segreSplitAxisOpen Y V z t) : segreAxisEndpoint swap Y X V (segreAxisData swap Y X V s z t) := by
  obtain ⟨nz,nt,t1,first,last⟩ := h
  have denom := mul_ne_zero ns nz
  have unit : 1-t≠0 := sub_ne_zero.mpr t1.symm
  have sum : (1-t)/(s*z)+t/(s*z)=(s*z)⁻¹ := by field_simp; ring
  have shift : z • V-t • Y+Y=z • V+(1-t) • Y := by rw [sub_smul,one_smul];abel
  simp only [segreAxisEndpoint,segreAxisData,rulingBlocks_add,add_zero,shift]
  refine ⟨⟨⟨fun e ↦ ((segreAxis_output_zero ..).mp e).elim (smul_ne_zero ns nx) first,
    fun e ↦ ((segreAxis_output_zero ..).mp e).elim (smul_ne_zero ns nx) last⟩,?_⟩,?_⟩
  · rw [sum]; exact mul_ne_zero (mul_ne_zero (div_ne_zero unit denom) (div_ne_zero nt denom)) (inv_ne_zero denom)
  · cases swap <;> funext i <;> fin_cases i <;> simp [segreRulingTensor,segreFourValues,segreAxisBlocks] <;> field_simp <;> ring

private theorem segreAxisData_unique (swap : Bool) (Y X V : Vec k 2) (nx : X≠0)
    (s z t S Z T : k) (ns : s≠0) (nz : z≠0) (nS : S≠0) (nZ : Z≠0)
    (eq : segreAxisData swap Y X V s z t=segreAxisData swap Y X V S Z T) : s=S ∧ z=Z ∧ t=T := by
  have first : (1-t)/(s*z)=(1-T)/(S*Z) := congrArg Prod.fst eq
  have last : t/(s*z)=T/(S*Z) := congrArg (fun x : k × k × Vec k 4 ↦ x.2.1) eq
  have blocks := axis_blocks_injective swap (show segreAxisBlocks swap (s • X) (z • V-t • Y)=
    segreAxisBlocks swap (S • X) (Z • V-T • Y) from congrArg (fun x : k × k × Vec k 4 ↦ x.2.2) eq)
  have ss := smul_left_injective k nx blocks.1
  subst S
  have recover (z t : k) (n : z≠0) : (1-t)/(s*z)+t/(s*z)=(s*z)⁻¹ := by field_simp; ring
  have prod : s*z=s*Z := inv_injective ((recover z t nz).symm.trans ((congrArg₂ (·+·) first last).trans (recover Z T nZ)))
  have zz := mul_left_cancel₀ ns prod
  subst Z
  exact ⟨rfl,rfl,(div_left_inj₀ (mul_ne_zero ns nz)).mp last⟩

private theorem segreAxisData_surj (swap : Bool) (Y X V : Vec k 2) (nx : X≠0) (nv : V≠0)
    (b r : k) (w : Vec k 4) (hit : segreAxisEndpoint swap Y X V (b,r,w)) :
    ∃ s z t : k,s≠0 ∧ segreSplitAxisOpen Y V z t ∧ segreAxisData swap Y X V s z t=(b,r,w) := by
  obtain ⟨⟨⟨old,new⟩,scalars⟩,equation⟩ := hit
  let m := b+r
  have nm : m≠0 := right_ne_zero_of_mul scalars
  have nb : b≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul scalars)
  have nr : r≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul scalars)
  obtain ⟨a,d,form⟩ : ∃ a d : Vec k 2,w=segreAxisBlocks swap a d := by
    cases swap
    · exact ⟨![w 0,w 1],![w 2,w 3],funext fun i ↦ by fin_cases i <;> rfl⟩
    · exact ⟨![w 2,w 3],![w 0,w 1],funext fun i ↦ by fin_cases i <;> rfl⟩
  have pure (i j : Fin 2) : a i*(m • d+r • Y) j=X i*V j := by
    have val := congrFun equation (rulingEntry swap i j)
    change b*segreFourValues w _+r*segreFourValues (w+segreAxisBlocks swap 0 Y) _=_ at val
    rw [form,rulingBlocks_add,add_zero] at val
    change b*segreRulingTensor swap a d _+r*segreRulingTensor swap a (d+Y) _=_ at val
    simp only [rulingEntry_value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,m] at val ⊢
    linear_combination val
  obtain ⟨s,ns,af,df⟩ := tensorFactors nx nv pure
  let z := (m*s)⁻¹
  let t := r/m
  have nz : z≠0 := inv_ne_zero (mul_ne_zero nm ns)
  have tref : t*m=r := div_mul_cancel₀ _ nm
  have t1 : t≠1 := fun eq ↦ nb (by have h := tref;rw [eq,one_mul] at h;dsimp only [m] at h;linear_combination h)
  have deq : d=z • V-t • Y := by
    funext j
    have h : m*d j+r*Y j=s⁻¹*V j := congrFun df j
    change d j=(m*s)⁻¹*V j-r/m*Y j
    field_simp [nm,ns] at h ⊢
    linear_combination h
  have endpt := congrArg (·+Y) deq
  rw [show z • V-t • Y+Y=z • V+(1-t) • Y by rw [sub_smul,one_smul];abel] at endpt
  have masks : segreSplitAxisOpen Y V z t := by
    refine ⟨nz,div_ne_zero nr nm,t1,?_,?_⟩
    · intro eq
      exact old (form ▸ ((segreAxis_output_zero ..).mpr (Or.inr (deq.trans eq))))
    · intro eq
      apply new
      change segreFourValues (w+segreAxisBlocks swap 0 Y)=0
      rw [form,rulingBlocks_add,add_zero]
      exact (segreAxis_output_zero ..).mpr (Or.inr (endpt.trans eq))
  refine ⟨s,z,t,ns,masks,?_⟩
  apply Prod.ext
  · change (1-r/m)/(s*(m*s)⁻¹)=b
    field_simp [ns,nm];dsimp [m];ring
  apply Prod.ext
  · change (r/m)/(s*(m*s)⁻¹)=r
    field_simp [ns,nm]
  · exact (congrArg₂ (segreAxisBlocks swap) af deq).symm.trans form.symm

def segreSplitAxisCoefficients (swap : Bool) (Y X V : Vec k 2) (d w : Vec k 4) : Vec k 4 :=
  ![dot w (segreAxisBlocks swap X 0),dot w (segreAxisBlocks swap 0 V),
    dot d (segreRulingTensor swap X V)-dot w (segreAxisBlocks swap 0 Y),dot d (segreRulingTensor swap X Y)]

private theorem segreAxisData_value (swap : Bool) (Y X V : Vec k 2) (d w : Vec k 4)
    (s z t : k) (ns : s≠0) (nz : z≠0) :
    let v := segreAxisData swap Y X V s z t
    let a := segreSplitAxisCoefficients swap Y X V d w
    v.2.1*dot d (segreFourValues (v.2.2+segreAxisBlocks swap 0 Y))+dot w v.2.2 =
      s*a 0+segreSplitAxisPhase (a 1) (a 2) (a 3) z t := by
  let T := segreAxisBlocks swap (s • X) (z • V-t • Y)
  let r := t/(s*z)
  have term : r • segreFourValues (T+segreAxisBlocks swap 0 Y)=
      t • segreRulingTensor swap X V+(t*(1-t)/z) • segreRulingTensor swap X Y := by
    cases swap <;> funext i <;> fin_cases i <;>
      simp [T,r,segreRulingTensor,segreAxisBlocks,segreFourValues] <;> field_simp <;> ring
  have linear : T=s • segreAxisBlocks swap X 0+z • segreAxisBlocks swap 0 V-t • segreAxisBlocks swap 0 Y := by
    cases swap <;> funext i <;> fin_cases i <;> simp [T,segreAxisBlocks]
  change r*(d ⬝ᵥ segreFourValues (T+segreAxisBlocks swap 0 Y))+w ⬝ᵥ T=_
  rw [show r*(d ⬝ᵥ segreFourValues (T+segreAxisBlocks swap 0 Y))=d ⬝ᵥ (r • segreFourValues (T+segreAxisBlocks swap 0 Y)) from by simp only [dotProduct_smul,smul_eq_mul],term,linear]
  change _=s*(w ⬝ᵥ segreAxisBlocks swap X 0)+
    (z*(w ⬝ᵥ segreAxisBlocks swap 0 V)+t*((d ⬝ᵥ segreRulingTensor swap X V)-(w ⬝ᵥ segreAxisBlocks swap 0 Y))+
      t*(1-t)*(d ⬝ᵥ segreRulingTensor swap X Y)/z)
  simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

/-- The nonzero pure tensor fibre, including each of its actual
endpoints, counted with its additive phase in either split orientation. -/
theorem segreSplitAxis_scalarChart [Fintype k] {n : ℕ} (F : Poly k n)
    (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (segreFourValues x))
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (swap : Bool) (Y X V : Vec k 2)
    (nx : X≠0) (nv : V≠0) (shift : (e h).2=segreAxisBlocks swap 0 Y)
    (freq : -normalCovector e l=segreRulingTensor swap X V)
    : let a := segreSplitAxisCoefficients swap Y X V (e h).1 (tangentCovector e l)
      scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l=
        (Fintype.card k:ℂ)^2 * ∑ v : k × k × k, if v.1≠0 ∧ segreSplitAxisOpen Y V v.2.1 v.2.2 then
          ψ (v.1*a 0+segreSplitAxisPhase (a 1) (a 2) (a 3) v.2.1 v.2.2) else 0 := by
  let a := segreSplitAxisCoefficients swap Y X V (e h).1 (tangentCovector e l)
  let keep (v : k × k × k) := v.1≠0 ∧ segreSplitAxisOpen Y V v.2.1 v.2.2
  let land := segreAxisEndpoint swap Y X V
  let param (v : k × k × k) := segreAxisData swap Y X V v.1 v.2.1 v.2.2
  let g (v : k × k × k) := v.1*a 0+segreSplitAxisPhase (a 1) (a 2) (a 3) v.2.1 v.2.2
  let phase (v : k × k × Vec k 4) := v.2.1*dot (e h).1 (segreFourValues (v.2.2+segreAxisBlocks swap 0 Y))+dot (tangentCovector e l) v.2.2
  have reindex : (∑ v : k × k × k, if keep v then ψ (g v) else 0) =
      ∑ v : k × k × Vec k 4, if land v then ψ (phase v) else 0 := by
    rw [←Finset.sum_filter,←Finset.sum_filter]
    apply Finset.sum_bij (fun v _ ↦ param v)
    · rintro ⟨s,z,t⟩ mem
      obtain ⟨ns,m⟩ := (Finset.mem_filter.mp mem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,segreAxisData_valid swap Y X V nx s z t ns m⟩
    · rintro ⟨s,z,t⟩ mem ⟨S,Z,T⟩ mem' eq
      obtain ⟨ns,m⟩ := (Finset.mem_filter.mp mem).2
      obtain ⟨nS,m'⟩ := (Finset.mem_filter.mp mem').2
      obtain ⟨rfl,rfl,rfl⟩ := segreAxisData_unique swap Y X V nx s z t S Z T ns m.1 nS m'.1 eq
      rfl
    · rintro ⟨b,r,x⟩ mem
      obtain ⟨s,z,t,ns,m,eq⟩ := segreAxisData_surj swap Y X V nx nv b r x (Finset.mem_filter.mp mem).2
      exact ⟨⟨s,z,t⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ns,m⟩,eq⟩
    · rintro ⟨s,z,t⟩ mem
      obtain ⟨ns,m⟩ := (Finset.mem_filter.mp mem).2
      exact congrArg ψ (segreAxisData_value swap Y X V (e h).1 (tangentCovector e l) s z t ns m.1).symm
  let U := {u : Vec k 4 | segreFourValues u≠0}
  have orth := normalPair_sumCoordinatesOn F e U segreFourValues (fun _ ↦ (0:k))
    (fun a x ↦ (form a x).trans (add_zero _).symm) ψ nt h l
  have equal : scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l =
      (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^4 * (∑ v : k × k × k, if keep v then ψ (g v) else 0) := by
    rw [reindex,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,land,segreAxisEndpoint,phase]
    simpa only [U,Set.mem_ofPred_eq,shift,freq,mul_zero,add_zero,zero_add] using orth
  have nz : (Fintype.card k:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^4=(Fintype.card k:ℂ)^2 by field_simp] at equal
  exact equal

/-- On every nonzero pure tensor frequency, the original normalized
sum has amplitude at most q^5. -/
theorem segreSplitAxis_scalarPiece_trivial [Fintype k] {n : ℕ} (F : Poly k n)
    (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (segreFourValues x))
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (swap : Bool) (Y X V : Vec k 2)
    (nx : X≠0) (nv : V≠0) (shift : (e h).2=segreAxisBlocks swap 0 Y)
    (freq : -normalCovector e l=segreRulingTensor swap X V)
    : ‖scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l‖≤(residueSize k)^5 := by
  rw [segreSplitAxis_scalarChart F e form ψ nt h l swap Y X V nx nv shift freq,norm_mul,norm_pow,Complex.norm_natCast]
  let q := residueSize k
  have bound (K : k × k × k → Prop) [DecidablePred K] (g : k × k × k → k) :
      ‖∑ v, if K v then ψ (g v) else 0‖≤q^3 := (norm_sum_le ..).trans (by calc
    _ ≤ ∑ _ : k × k × k,(1:ℝ) := Finset.sum_le_sum fun v _ ↦ by split_ifs <;> simp [AddChar.norm_apply]
    _ = _ := by simp [q,residueSize];ring)
  exact (mul_le_mul_of_nonneg_left (bound _ _) (sq_nonneg q)).trans_eq (by ring)

/-- In either split orientation, one binary displacement is zero and
the other is Y. For a nonzero rank-one output frequency −X⊗V the four
coefficients written here are evaluated in the actual residue frame. -/
theorem segreSplitAxis_scalarPiece [Fintype k] {n : ℕ} (F : Poly k n)
    (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (segreFourValues x))
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (swap : Bool) (Y X V : Vec k 2)
    (ny : Y≠0) (nx : X≠0) (nv : V≠0) (shift : (e h).2=segreAxisBlocks swap 0 Y)
    (freq : -normalCovector e l=segreRulingTensor swap X V)
    (active : let w := tangentCovector e l; let d := (e h).1
      dot w (segreAxisBlocks swap X 0)≠0 ∨ dot w (segreAxisBlocks swap 0 V)≠0 ∨
      dot d (segreRulingTensor swap X V)-dot w (segreAxisBlocks swap 0 Y)≠0 ∨ dot d (segreRulingTensor swap X Y)≠0) :
    ‖scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) h l‖≤7*(residueSize k)^4 := by
  let a := segreSplitAxisCoefficients swap Y X V (e h).1 (tangentCovector e l)
  have bound := segreSplitAxis_nonconstant ψ nt Y V ny (a 0) (a 1) (a 2) (a 3) active
  rw [segreSplitAxis_scalarChart F e form ψ nt h l swap Y X V nx nv shift freq,norm_mul,norm_pow,Complex.norm_natCast]
  simp only [Fintype.sum_prod_type]
  let q := residueSize k
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg q)).trans_eq (by change q^2*(7*q^2)=7*q^4;ring)

end DimensionGrowth
