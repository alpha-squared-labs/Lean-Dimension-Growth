/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularDirectionSlice
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentreTotal
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import Mathlib.Tactic

/-! Restrict the original eight-variable pair transform to the nonzero
normal ray (1,0) in its adapted frame. The output equations, translated
endpoint opens and the quadratic phase specialize simultaneously. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightSingularDirection
open MovingEightPair
open MovingEightZeroCentre (weights)
variable {k : Type} [Field k]

def rayTail (s y : k) (z : Vec k 2) : Vec k 5 := ![s,0,y,z 0,z 1]

private theorem normal_ray (s y : k) (z : Vec k 2) :
    normal (rayTail s y z) = s • (![1,0] : Vec k 2) := by
  funext i; fin_cases i <;> simp [normal,rayTail]

private theorem cut_ray (P : Pencil k 2) (H : Poly k 2) (h : Vec k 8) (r s y : k) (z : Vec k 2) :
    (onOpen P H (rayTail s y z-r • back (m:=3) h) ∧ onOpen P H (rayTail s y z+(1-r) • back (m:=3) h)) ↔
      endpoints P H h r s y := by
  have minus : normal (rayTail s y z-r • back (m:=3) h) = ![s+(-r)*h 3,(-r)*h 4] := by
    funext i; fin_cases i <;> simp [normal,rayTail,back,sub_eq_add_neg]
  have plus : normal (rayTail s y z+(1-r) • back (m:=3) h) = ![s+(1-r)*h 3,(1-r)*h 4] := by
    funext i; fin_cases i <;> simp [normal,rayTail,back]
  simp only [onOpen,endpoints,minus,plus]
  simp [rayTail,back,sub_eq_add_neg]

private theorem compatible_ray (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (h l : Vec k 8)
    (u r s y : k) (z : Vec k 2) :
    compatible b H h l u r (rayTail s y z) ↔ outputs P b H h l u r s y := by
  have eq3 (v w : Vec k 3) : v=w ↔ v 0=w 0 ∧ v 1=w 1 ∧ v 2=w 2 := by
    refine ⟨fun e ↦ e ▸ ⟨rfl,rfl,rfl⟩,?_⟩
    rintro ⟨h₀,h₁,h₂⟩; funext i; fin_cases i <;> assumption
  have norm : normal (back (m:=3) h)=![h 3,h 4] := by funext i; fin_cases i <;> rfl
  have vars : h ∘ (![3,4] : Fin 2 → Fin 8) = ![h 3,h 4] := by funext i; fin_cases i <;> rfl
  rw [compatible,eq3]
  simp only [output,normal_ray,(hb _).eval_smul,hH.eval_smul,norm]
  simp [outputs,residual,rayTail,weights,eval_rename,vars,front,back]
  constructor <;> rintro ⟨e,f,g⟩ <;> refine ⟨?_,?_,?_⟩ <;> first | linear_combination e | linear_combination f | linear_combination g

variable [NeZero (2:k)] [NeZero (3:k)]

private theorem phase_ray {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (h l : Vec k 8) (u r s y : k) (z : Vec k 2) :
    phase F P h l u r (rayTail s y z) = scalarPhase F P h l u r s y + binaryPhase P b H h l u r s z := by
  let W i := eval h (weights P b H i)
  have coords (v : Vec k 8) (a x : k) (w : Vec k 2) : dot v (Fin.append (0 : Vec k 3) (rayTail a x w)) =
      v 3*a+v 5*x+v 6*w 0+v 7*w 1 := by
    rw [dot_append (s:=3) (b:=5),show dot (front (n:=5) v) 0=0 from dotProduct_zero _,zero_add]
    simp [rayTail,dot,back,Fin.sum_univ_succ]; ring
  have zeroGrad (w : Vec k 2) := MovingEightZeroCentre.gradient_zeroTail hom P b H hb hH model h 0 w
  have coeff (w : Vec k 2) : gradientAt F h 6*w 0+gradientAt F h 7*w 1=W 6*w 0+W 7*w 1 := by
    have test := zeroGrad w
    rw [show dot (Fin.append (0 : Vec k 3) (MovingEightZeroCentre.zeroTail 0 w)) (gradientAt F h) =
        dot (gradientAt F h) (Fin.append (0 : Vec k 3) (rayTail 0 0 w)) from dotProduct_comm ..,coords] at test
    simpa [W] using test
  have g₀ : gradientAt F h 6=W 6 := by simpa using coeff ![1,0]
  have g₁ : gradientAt F h 7=W 7 := by simpa using coeff ![0,1]
  have bz : (![z 0,z 1] : Vec k 2)=z := by funext i; fin_cases i <;> rfl
  rw [phase,coords]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,g₀,g₁,remainder,normal_ray,
    (P.bquad _).eval_smul,P.cubic.eval_smul]
  simp [rayTail,bz,scalarPhase,binaryPhase,Pencil.matrix,quad,dot,Matrix.mulVec,dotProduct,Fin.sum_univ_two,W,gradientAt]
  ring

variable [Fintype k]

/-- The centre sum from `MovingEightPair.original_eq_centre` restricted to
the nonzero multiples of the first normal basis vector. -/
def raySlicedSum (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) : ℂ :=
  (Fintype.card k:ℂ) * ∑ u ∈ univ.filter (fun c : k ↦ c ≠ 0), ∑ r ∈ quadricZeroCentreRatios k,
    ∑ y : Vec k 5, if y 0 ≠ 0 ∧ y 1=0 then centreTerm ψ F P b H h l u r y else 0

omit [NeZero (2:k)] [NeZero (3:k)] in
private theorem ray_sum (f : Vec k 5 → ℂ) :
    (∑ y : Vec k 5, if y 0 ≠ 0 ∧ y 1=0 then f y else 0) =
      ∑ s : k, if s ≠ 0 then ∑ y : k, ∑ z : Vec k 2, f (rayTail s y z) else 0 := by
  let e₅ := Fin.consEquiv (fun _ : Fin 5 ↦ k)
  let e₄ := Fin.consEquiv (fun _ : Fin 4 ↦ k)
  let e₃ := Fin.consEquiv (fun _ : Fin 3 ↦ k)
  have grid (g : Vec k 5 → ℂ) : (∑ y, g y) = ∑ s : k, ∑ a : k, ∑ y : k, ∑ z : Vec k 2, g (e₅ (s,e₄ (a,e₃ (y,z)))) := by
    rw [←e₅.sum_comp g,Fintype.sum_prod_type]
    apply sum_congr rfl; intro s _
    rw [←e₄.sum_comp (fun t ↦ g (e₅ (s,t))),Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _
    rw [←e₃.sum_comp (fun t ↦ g (e₅ (s,e₄ (a,t)))),Fintype.sum_prod_type]
  rw [grid]
  apply sum_congr rfl; intro s _
  have gridVal (a y : k) (z : Vec k 2) : e₅ (s,e₄ (a,e₃ (y,z)))=![s,a,y,z 0,z 1] := by
    funext i; fin_cases i <;> rfl
  by_cases nz : s ≠ 0
  · rw [ite_eq_left nz]
    have inner (a : k) : (∑ y : k, ∑ z : Vec k 2, if (e₅ (s,e₄ (a,e₃ (y,z)))) 0 ≠ 0 ∧
        (e₅ (s,e₄ (a,e₃ (y,z)))) 1=0 then f (e₅ (s,e₄ (a,e₃ (y,z)))) else 0) =
        if a=0 then ∑ y : k, ∑ z : Vec k 2, f (rayTail s y z) else 0 := by
      by_cases zero : a=0 <;> simp [gridVal,nz,zero,rayTail]
    simp_rw [inner]; simp
  · simp [gridVal,nz]

/-- Exact specialization of the original centre integrand to the singular
ray, with the original scalar and ratio domains and the same normalizer. -/
theorem raySlicedSum_eq {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (h l : Vec k 8) :
    raySlicedSum ψ F P b H h l = slice ψ F P b H h l := by
  classical
  rw [raySlicedSum,slice,Finset.sum_filter]
  congr 1
  apply sum_congr rfl; intro u _
  by_cases nu : u ≠ 0
  swap
  · simp [nu]
  rw [ite_eq_left nu,quadricZeroCentreRatios,Finset.sum_filter]
  apply sum_congr rfl; intro r _
  by_cases nr : r ≠ 0 ∧ r ≠ 1
  swap
  · simp [nu,←and_assoc,nr]
  rw [ite_eq_left nr,ray_sum]
  apply sum_congr rfl; intro s _
  by_cases ns : s ≠ 0
  swap
  · simp [ns]
  simp only [ite_eq_left ns,ite_eq_left (And.intro nu (And.intro nr.1 (And.intro nr.2 ns)))]
  apply sum_congr rfl; intro y _
  have keep (z : Vec k 2) : ((onOpen P H (rayTail s y z-r • back (m:=3) h) ∧
      onOpen P H (rayTail s y z+(1-r) • back (m:=3) h)) ∧ compatible b H h l u r (rayTail s y z)) ↔
      outputs P b H h l u r s y ∧ endpoints P H h r s y := by
    rw [cut_ray,compatible_ray P b H hb hH,and_comm]
  by_cases live : outputs P b H h l u r s y ∧ endpoints P H h r s y
  · simp_rw [centreTerm,keep,ite_eq_left live,phase_ray hom P b H hb hH model,AddChar.map_add_eq_mul,←mul_sum]
    simp [binaryTerm,phaseSum]
  · simp [centreTerm,keep,live]

/-- The two amplitude rows on the actual nonzero singular ray of the
nonopposite endpoint transform, over the original residue field. -/
theorem raySlicedSum_rows {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (rad : Bool)
    (row : rad = true → ∀ j, P.M₀ 1 j=0) (nonzero : ray rad P b H ≠ 0) (h l : Vec k 8) :
    ‖raySlicedSum ψ F P b H h l‖ ≤ 2*residueSize k^(5-(P.M₀.rank:ℝ)/2) ∧
      (Fin.append h l ∉ exceptional rad P b H → ‖raySlicedSum ψ F P b H h l‖ ≤ 2*residueSize k^(4-(P.M₀.rank:ℝ)/2)) := by
  rw [raySlicedSum_eq hom P b H hb hH model]
  exact slice_rows ψ nt odd rad F P b H row nonzero h l

/-- Split the original nonopposite trace into the fixed normal ray and its
complement, transporting the shift and frequency through the adapted frame. -/
theorem original_eq_ray_add_complement {f t : ℕ} (E : Endpoint k 8 f t) (cube : E.F.IsHomogeneous 3)
    (e : Vec k 8 ≃ₗ[k] Vec k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (e (Fin.append a y)) E.F=dot a (output b H y)+remainder P y)
    (mask : ∀ x, geomGrid E.openSet (e x) ↔ onOpen P H (back (m:=3) x))
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (h l : Vec k 8) :
    let F := linearPullback e.toLinearMap E.F
    let p := e.symm h
    let w := quotientFourierFrequency e.toLinearMap l
    E.original ψ h l true = raySlicedSum ψ F P b H p w + (Fintype.card k:ℂ) *
      ∑ u ∈ univ.filter (fun c : k ↦ c ≠ 0), ∑ r ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5,
        if y 0 ≠ 0 ∧ y 1=0 then 0 else centreTerm ψ F P b H p w u r y := by
  intro F p w
  rw [MovingEightPair.original_eq_centre E cube e P b H hb hH model mask ψ nt,raySlicedSum,←mul_add]
  congr 1
  simp_rw [←sum_add_distrib]
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro y _
  split_ifs <;> simp [F,p,w]

end DimensionGrowth.MovingEightSingularDirection
