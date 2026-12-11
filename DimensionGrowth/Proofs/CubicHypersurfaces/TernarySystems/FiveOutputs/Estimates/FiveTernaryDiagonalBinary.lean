/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoCoordinates
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryDiagonalPencil
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.TernaryVeroneseScalarBound
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLinePhase

/-! On the distinguished rational plane the residual cubic belongs to
the ideal of the two quadratics. The shear is fixed before the
displacement, scalar frequencies and additive character are chosen. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def binaryPlanePoint (x : Vec k 2) : Vec k 3 := ![x 0,x 1,0]
def binaryPlaneFront {n : ℕ} (x : Vec k (n+2)) : Vec k 2 := ![x 0,x 1]
def binaryPlaneFrequency (v : Vec k 5) : Prop := v 2=0 ∧ v 3=0 ∧ v 4=0

private theorem cubicOnPlane (G : Poly k 3) (hom : G.IsHomogeneous 3) :
    ∃ g h i j : k,∀ x : Vec k 2,eval (binaryPlanePoint x) G=g*x 0^3+h*x 0^2*x 1+i*x 0*x 1^2+j*x 1^3 := by
  let e : Vec k 3 := ![1,0,0]
  let f : Vec k 3 := ![0,1,0]
  obtain ⟨u,v,expand⟩ := zeroLine_cubicCoefficients G hom e f
  refine ⟨eval e G,u,v,eval f G,fun x ↦ ?_⟩
  have eq : binaryPlanePoint x=x 0 • e+x 1 • f := by funext r; fin_cases r <;> simp [binaryPlanePoint,e,f]
  rw [eq,expand]
  ring

/-- A k-linear shear in the two binary output coordinates absorbs the
whole restricted cubic. The parameter κ can have any nonzero square class. -/
theorem fiveTernary_diagonalBinary_shear (G : Poly k 3) (hom : G.IsHomogeneous 3) (κ : k) (nk : κ≠0) :
    ∃ Λ : Vec k 2 →ₗ[k] Vec k 2,∀ x,eval (binaryPlanePoint x) G=dot (Λ x) (binaryDiagonalValue κ x) := by
  obtain ⟨g,h,i,j,expand⟩ := cubicOnPlane G hom
  let A : Mat k 2 := !![g,j/κ;h-j/κ,i-κ*g]
  refine ⟨A.mulVecLin,fun x ↦ ?_⟩
  rw [expand]
  simp [dot,A,binaryDiagonalValue,mulVec,dotProduct,Fin.sum_univ_two]
  field_simp
  ring

private theorem binaryPoint_add (x y : Vec k 2) : binaryPlanePoint (x+y)=binaryPlanePoint x+binaryPlanePoint y := by
  funext i; fin_cases i <;> simp [binaryPlanePoint]

private theorem restorePoint (p : Vec k 3) (inside : p 2=0) : binaryPlanePoint (binaryPlaneFront p)=p := by
  funext i; fin_cases i <;> first | rfl | exact inside.symm

private theorem appendTwo (y : Vec k 2) : Fin.append y (0:Vec k 3)=![y 0,y 1,0,0,0] := by
  funext i; fin_cases i <;> rfl

private theorem binaryReading (κ : k) (x : Vec k 2) :
    ternaryRankTwoValue κ (binaryPlanePoint x)=Fin.append (binaryDiagonalValue κ x) (0:Vec k 3) := by
  rw [appendTwo]
  funext i; fin_cases i <;> simp [ternaryRankTwoValue,binaryPlanePoint,binaryDiagonalValue]

private theorem pairReading (x : Vec k 5) (y : Vec k 2) :
    dot x (Fin.append y (0:Vec k 3))=dot (binaryPlaneFront x) y := by
  simp [dot,binaryPlaneFront,appendTwo,Fin.sum_univ_succ]

private theorem tangentReading (w : Vec k 3) (x : Vec k 2) : dot w (binaryPlanePoint x)=dot (binaryPlaneFront w) x := by
  simp [dot,binaryPlanePoint,binaryPlaneFront,Fin.sum_univ_succ]

/-- The scalar sum on the distinguished plane, after its residual-cubic
shear. Both originally allowed zero endpoints are included. -/
theorem fiveTernary_diagonalBinary_sum [Fintype k] (ψ : AddChar k ℂ) (G : Poly k 3) (κ : k)
    (Λ : Vec k 2 →ₗ[k] Vec k 2) (shear : ∀ x,eval (binaryPlanePoint x) G=dot (Λ x) (binaryDiagonalValue κ x))
    (c v : Vec k 5) (p w : Vec k 3) (hp : p 2=0) (hv : binaryPlaneFrequency v) :
    let z := binaryPlaneFront p
    let y := binaryPlaneFront v
    let d := binaryPlaneFront c+Λ z
    let l := binaryPlaneFront w-(dotProductEquiv k (Fin 2)).symm ((dotProductEquiv k (Fin 2) y).comp Λ)
    ternaryScalarFibreSum ψ (ternaryRankTwoValue κ) G c p v w=binaryDiagonalScalarSum ψ κ d z y l := by
  intro z y d l
  let Q := binaryDiagonalValue κ
  let D := ternaryRankTwoValue κ
  have typ : Fin.append y (0:Vec k 3)=v := by
    funext i; fin_cases i <;> first | rfl | exact hv.1.symm | exact hv.2.1.symm | exact hv.2.2.symm
  have proj (u : Vec k 2) : D (binaryPlanePoint u)=Fin.append (Q u) (0:Vec k 3) := binaryReading κ u
  have shift (u : Vec k 2) : binaryPlanePoint u+p=binaryPlanePoint (u+z) := by rw [binaryPoint_add,restorePoint p hp]
  have front (u : Vec k 2) : binaryPlaneFront (D (binaryPlanePoint u))=Q u := by rw [proj]; rfl
  have co (u : Vec k 2) (b r : k) :
      b • D (binaryPlanePoint u)+r • D (binaryPlanePoint u+p)= -v ↔ b • Q u+r • Q (u+z)= -y := by
    rw [shift]
    constructor
    · intro h
      exact funext fun i ↦ by
        rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
        · exact congrFun h 0
        · exact congrFun h 1
    · intro h
      funext i; fin_cases i <;> first | exact congrFun h 0 | exact congrFun h 1 |
        simp [D,ternaryRankTwoValue,binaryPlanePoint,hv.1,hv.2.1,hv.2.2]
  let f := (dotProductEquiv k (Fin 2) y).comp Λ
  have fval (u : Vec k 2) : dot ((dotProductEquiv k (Fin 2)).symm f) u=dot y (Λ u) :=
    congrArg (fun g : Module.Dual k (Vec k 2) ↦ g u) ((dotProductEquiv k (Fin 2)).apply_symm_apply f)
  have phase (u : Vec k 2) (b r : k) (eq : b • Q u+r • Q (u+z)= -y) :
      b*eval (binaryPlanePoint u) G+r*(dot c (D (binaryPlanePoint u+p))+eval (binaryPlanePoint u+p) G)+dot w (binaryPlanePoint u)=
        r*dot d (Q (u+z))+dot l u := by
    have inner := congrArg (fun a ↦ (Λ u) ⬝ᵥ a) eq
    simp only [dotProduct_add,dotProduct_smul,dotProduct_neg,smul_eq_mul] at inner
    have eq' : b*dot (Λ u) (Q u)+r*dot (Λ u) (Q (u+z))= -dot y (Λ u) := inner.trans (congrArg Neg.neg (dotProduct_comm ..))
    rw [shift,shear,shear,proj,pairReading,tangentReading,map_add]
    change b*dot (Λ u) (Q u)+r*(dot (binaryPlaneFront c) (Q (u+z))+(Λ u+Λ z) ⬝ᵥ Q (u+z))+dot (binaryPlaneFront w) u=
      r*((binaryPlaneFront c+Λ z) ⬝ᵥ Q (u+z))+(binaryPlaneFront w-(dotProductEquiv k (Fin 2)).symm f) ⬝ᵥ u
    rw [add_dotProduct,add_dotProduct,sub_dotProduct,show (dotProductEquiv k (Fin 2)).symm f ⬝ᵥ u=dot y (Λ u) from fval u]
    change b*dot (Λ u) (Q u)+r*(dot (binaryPlaneFront c) (Q (u+z))+(dot (Λ u) (Q (u+z))+dot (Λ z) (Q (u+z))))+dot (binaryPlaneFront w) u=
      r*(dot (binaryPlaneFront c) (Q (u+z))+dot (Λ z) (Q (u+z)))+(dot (binaryPlaneFront w) u-dot y (Λ u))
    linear_combination eq'
  let F (b r : k) (x : Vec k 3) := if b*r*(b+r)≠0 ∧ b • D x+r • D (x+p)= -v then
    ψ (b*eval x G+r*(dot c (D (x+p))+eval (x+p) G)+dot w x) else 0
  let B (u : Vec k 2) (b r : k) := if b*r*(b+r)≠0 ∧ b • Q u+r • Q (u+z)= -y then ψ (r*dot d (Q (u+z))+dot l u) else 0
  have inner (b r : k) : (∑ x : Vec k 3,F b r x)=∑ u : Vec k 2,B u b r := by
    let embed := binaryPlanePoint (k:=k)
    have inj : Function.Injective embed := fun u v h ↦ funext fun i ↦ by
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact congrFun h 0
      · exact congrFun h 1
    have real (x : Vec k 3) (hit : b*r*(b+r)≠0 ∧ b • D x+r • D (x+p)= -v) : x 2=0 := by
      have a : b*x 2^2+r*(x 2+p 2)^2= -(v 4) := congrFun hit.2 4
      have z' : (b+r)*x 2^2=0 := by rw [hp,hv.2.2,neg_zero,add_zero] at a; linear_combination a
      exact (pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp z').resolve_left (right_ne_zero_of_mul hit.1))
    have reduce : (∑ x : Vec k 3,F b r x)=∑ x∈Finset.univ.image embed,F b r x :=
      (Finset.sum_subset (Finset.subset_univ _) (fun x _ out ↦ by
        apply ite_eq_right
        intro h
        exact out (Finset.mem_image.mpr ⟨binaryPlaneFront x,Finset.mem_univ _,restorePoint x (real x h)⟩))).symm
    rw [reduce,Finset.sum_image (fun _ _ _ _ h ↦ inj h)]
    apply Finset.sum_congr rfl
    intro u _
    change F b r (binaryPlanePoint u)=B u b r
    simp only [F,B,co]
    by_cases valid : b*r*(b+r)≠0 ∧ b • Q u+r • Q (u+z)= -y
    · rw [ite_eq_left valid,ite_eq_left valid,phase u b r valid.2]
    · rw [ite_eq_right valid,ite_eq_right valid]
  change (∑ b : k,∑ r : k,∑ x : Vec k 3,F b r x)=∑ u : Vec k 2,∑ b : k,∑ r : k,B u b r
  simp_rw [inner]
  calc
    _ = ∑ b : k,∑ u : Vec k 2,∑ r : k,B u b r := Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = _ := Finset.sum_comm

end DimensionGrowth
