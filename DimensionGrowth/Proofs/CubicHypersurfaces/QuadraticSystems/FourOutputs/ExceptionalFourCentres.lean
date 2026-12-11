/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourNormal
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection

/-! Coordinates of the nonopposite two-endpoint incidence of `Claim.exceptionalFourOutputModel`.
The second coordinate of the translated centre separates a finite-fibre
stratum from a conic times two unrestricted coordinates. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.ExceptionalFour
variable {k : Type} [Field k]

theorem scalar_interpolation (p z : Vec k 4) (U ρ : k) (nρ : ρ≠0) (n1 : 1-ρ≠0) :
    (U/ρ) • output (z-ρ • p) + (U/(1-ρ)) • output (z-ρ • p+p) =
      (U/(ρ*(1-ρ))) • output z + U • output p := by
  funext i
  fin_cases i <;> simp [output] <;> field_simp <;> ring

/-- The original endpoint and both scalar coordinates when the translated
centre has zero second coordinate. -/
def centreChart (p : Vec k 4) (U ρ X Z W : k) : Vec k (4+2) :=
  Fin.append (![X,0,Z,W]-ρ • p) ![U/ρ,U/(1-ρ)]

/-- On the two endpoint opens the last three output entries fix the
scalar U, while the first gives the conic and leaves Z,W arbitrary. -/
theorem centreChart_mem_iff (C : Poly k 4) (hC : C.IsHomogeneous 3) (p v : Vec k 4)
    (py : p 1≠0) (U ρ X Z W : k) (nU : U≠0) (nρ : ρ≠0) (n1 : 1-ρ≠0) :
    centreChart p U ρ X Z W ∈ twoEndpointFiber (normal C hC) p v ↔
    X^2 = (-(v 0+U*p 0^2)/U)*ρ*(1-ρ) ∧
    v 1= -(U*p 1^2) ∧ v 2= -(U*(p 1*p 2)) ∧ v 3= -(U*(p 1*p 3)) := by
  let z : Vec k 4 := ![X,0,Z,W]
  let t := z-ρ • p
  let b := U/ρ
  let r := U/(1-ρ)
  have bsum : b+r=U/(ρ*(1-ρ)) := by dsimp [b,r]; field_simp; ring
  have live : b*r*(b+r)≠0 := by
    rw [bsum]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero nU nρ) (div_ne_zero nU n1))
      (div_ne_zero nU (mul_ne_zero nρ n1))
  have leftY : t 1≠0 := by change 0-ρ*p 1≠0; simp [nρ,py]
  have rightY : (t+p) 1≠0 := by
    change 0-ρ*p 1+p 1≠0
    rw [show 0-ρ*p 1+p 1=(1-ρ)*p 1 by ring]
    exact mul_ne_zero n1 py
  have active (s : Vec k 4) (ns : s 1≠0) : output s≠0 := by
    intro zero
    exact (pow_ne_zero 2 ns) (congrFun zero 1)
  have head : front (centreChart p U ρ X Z W)=t := funext (Fin.append_left t _)
  have tail : back (centreChart p U ρ X Z W)=![b,r] := funext (Fin.append_right t _)
  change (_ * _ * (_ + _)≠0 ∧ (normal C hC).mapValue _ ≠0 ∧ (normal C hC).mapValue _ ≠0 ∧ _) ↔ _
  simp only [head,tail,normal_value,Matrix.cons_val_zero,Matrix.cons_val_one]
  change (b*r*(b+r)≠0 ∧ output t≠0 ∧ output (t+p)≠0 ∧ b • output t+r • output (t+p) = -v) ↔ _
  refine (and_iff_right live).trans ((and_iff_right (active t leftY)).trans
    ((and_iff_right (active (t+p) rightY)).trans ?_))
  rw [scalar_interpolation p z U ρ nρ n1]
  have first : U/(ρ*(1-ρ))*X^2+U*p 0^2 = -(v 0) ↔ X^2 = (-(v 0+U*p 0^2)/U)*ρ*(1-ρ) := by
    field_simp
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro eq
    have one := congrFun eq 1
    have two := congrFun eq 2
    have three := congrFun eq 3
    simp [z,output] at one two three
    exact ⟨first.mp (congrFun eq 0),by linear_combination one,by linear_combination two,by linear_combination three⟩
  rintro ⟨x,y,u,w⟩
  funext i
  fin_cases i
  · exact first.mpr x
  · simp [z,output,y]
  · simp [z,output,u]
  · simp [z,output,w]

/-- Every endpoint of the zero-y-centre stratum with the first endpoint
open comes from this chart, including the scalar normalization. -/
theorem centreChart_covers (p : Vec k 4) (q : Vec k (4+2))
    (live : back q 0*back q 1*(back q 0+back q 1)≠0) (openY : front q 1≠0)
    (centreY : ((back q 0+back q 1) • front q+back q 1 • p) 1=0) :
    p 1≠0 ∧ ∃ U ρ X Z W : k, U≠0 ∧ ρ≠0 ∧ 1-ρ≠0 ∧ q=centreChart p U ρ X Z W ∧
      U=back q 0*back q 1/(back q 0+back q 1) ∧ ρ=back q 1/(back q 0+back q 1) := by
  let b := back q 0
  let r := back q 1
  let ρ := r/(b+r)
  let U := b*r/(b+r)
  let c := front q+ρ • p
  have nb : b≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul live)
  have nr : r≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul live)
  have ns : b+r≠0 := right_ne_zero_of_mul live
  have nρ : ρ≠0 := div_ne_zero nr ns
  have one : 1-ρ=b/(b+r) := by dsimp [ρ]; field_simp; ring
  have n1 : 1-ρ≠0 := one ▸ div_ne_zero nb ns
  have cy : c 1=0 := by
    change (b+r)*front q 1+r*p 1=0 at centreY
    change front q 1+r/(b+r)*p 1=0
    field_simp
    linear_combination centreY
  have py : p 1≠0 := by intro zero; exact openY (by simpa [c,zero] using cy)
  refine ⟨py,U,ρ,c 0,c 2,c 3,div_ne_zero (mul_ne_zero nb nr) ns,nρ,n1,?_,rfl,rfl⟩
  have base : ![c 0,0,c 2,c 3]=c := by funext i;fin_cases i <;> first | rfl | exact cy.symm
  have first : U/ρ=b := by dsimp [U,ρ]; field_simp
  have second : U/(1-ρ)=r := by rw [one];dsimp [U]; field_simp
  unfold centreChart
  rw [base,show c-ρ • p=front q from add_sub_cancel_right ..,first,second]
  funext i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right i => rw [Fin.append_right]; fin_cases i <;> rfl

/-- The exceptional three-dimensional centre can occur only in
codimension at least two in the original displacement-output pair. -/
theorem centreY_occurrence_codim [Infinite k] (C : Poly k 4) (hC : C.IsHomogeneous 3) :
    codimAtLeast {z : Vec k (4+4) | ∃ q ∈ twoEndpointFiber (normal C hC) (front z) (back z),
      front q 1≠0 ∧ ((back q 0+back q 1) • front q+back q 1 • front z) 1=0} 2 := by
  let S := {z : Vec k (4+4) | ∃ q ∈ twoEndpointFiber (normal C hC) (front z) (back z),
    front q 1≠0 ∧ ((back q 0+back q 1) • front q+back q 1 • front z) 1=0}
  let u : Poly k (4+2) := X ((1 : Fin 2).natAdd 4)
  let x (i : Fin 4) : Poly k (4+2) := X (i.castAdd 2)
  let G : Fin (4+4) → Poly k (4+2) := Fin.append x
    ![X ((0 : Fin 2).natAdd 4),-(u*x 1^2),-(u*(x 1*x 2)),-(u*(x 1*x 3))]
  have sub : S ⊆ parametrizedImage (Set.univ : Set (Vec k 4)) G := by
    rintro z ⟨q,mem,openY,zero⟩
    let p : Vec k 4 := front z
    let v : Vec k 4 := back z
    obtain ⟨py,U,ρ,X,Z,W,nU,nρ,n1,eq,_,_⟩ := centreChart_covers p q mem.1 openY zero
    obtain ⟨_,y,third,fourth⟩ := (centreChart_mem_iff C hC p v py U ρ X Z W nU nρ n1).mp (eq ▸ mem)
    refine ⟨p,Set.mem_univ _,![v 0,U],?_⟩
    funext i
    cases i using Fin.addCases with
    | left i => simp [G,x,p,front]
    | right i =>
      change eval _ (G (i.natAdd 4))=v i
      rw [show G (i.natAdd 4)=_ from Fin.append_right x _ i]
      have point (j : Fin 4) : eval (Fin.append p ![v 0,U]) (x j)=p j := by
        simp only [x,eval_X,Fin.append_left]
      have scalar : eval (Fin.append p ![v 0,U]) u=U := by
        simp only [u,eval_X,Fin.append_right]; rfl
      have free : eval (Fin.append p ![v 0,U]) (MvPolynomial.X ((0:Fin 2).natAdd 4))=v 0 :=
        by rw [eval_X,Fin.append_right]; rfl
      fin_cases i
      · exact free
      all_goals simp [point,scalar,y,third,fourth]
  exact Or.inr ⟨by decide,(affineDim_mono sub).trans ((parametrizedImage_dimension Set.univ G).trans
    (by rw [affineDim_univ];norm_num))⟩

end DimensionGrowth.ExceptionalFour
