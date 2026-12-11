/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveLineOffsets
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarGoodIntegerGraphs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The directions of possible lines in a ternary slice are the points of
the finite intersection at infinity. Each gives a nonzero polynomial for
the exceptional offsets. Both its degree and the number of directions are
uniform before the field and displacement are chosen. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {s : ℕ}

def fourPolarTernaryHead (k : Type) [Field k] (s : ℕ) : Vec k 3 →ₗ[k] Vec k (3+s) where
  toFun x := Fin.append x 0
  map_add' x y := funext fun i ↦ by cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  map_smul' a x := funext fun i ↦ by cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

private def ternaryTail (k : Type) [Field k] (s : ℕ) : Vec k s →ₗ[k] Vec k (3+s) where
  toFun z := Fin.append 0 z
  map_add' x y := funext fun i ↦ by cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  map_smul' a x := funext fun i ↦ by cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

private theorem ternaryAppend (x : Vec k 3) (z : Vec k s) :
    fourPolarTernaryHead k s x+ternaryTail k s z=Fin.append x z := by
  funext i
  cases i using Fin.addCases <;> simp [fourPolarTernaryHead,ternaryTail,-Fin.natAdd_eq_addNat]

private theorem ternaryDirection_scalar {k : Type} [Field k] {d : ℕ} {g : Poly k 3} (hom : g.IsHomogeneous d)
    {v : Vec k 3} (zero : eval v g=0) : v ⬝ᵥ gradientAt g v=0 := by
  have h := congrArg (eval v) hom.sum_X_mul_pderiv
  simpa only [map_sum,map_mul,eval_X,map_nsmul,zero,nsmul_zero,dotProduct,gradientAt] using h

private theorem ternaryDirection_offset [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] {F : Poly k (3+s)}
    (hom : F.IsHomogeneous 3) (h : Vec k (3+s))
    (noSpace : ∀ U : Submodule k (Vec k (3+s)),finrank k U=s+1 → ∃ w∈U,eval w F≠0)
    (v : Vec k 3) (nv : v≠0) :
    let I := fourPolarTernaryHead k s
    let Q := linearPullback I (polar F h)
    let G := linearPullback I F
    eval v Q=0 → eval v G=0 → singularCI ![Q,G]⊆{0} →
    ∃ P : Poly k s,P≠0 ∧ P.totalDegree≤3 ∧ ∀ z : Vec k s,
      (∃ x : Vec k 3, ∀ t : k,eval (Fin.append (x+t • v) z) F=0 ∧ eval (Fin.append (x+t • v) z+h) F=0) →
        eval z P=0 := by
  intro I Q G qv gv smooth
  let V := I v
  let A := (jacobian ![Q,G] v).mulVecLin
  let L := (jacobian ![polar F h,F] V).mulVecLin
  let D := L.comp (ternaryTail k s)
  have rank : Fintype.card (Fin 2)≤(jacobian ![Q,G] v).rank := by
    by_contra! low
    exact nv (smooth ⟨by simpa [Fin.forall_fin_two] using And.intro qv gv,by simpa using low⟩)
  have sur : Function.Surjective A := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm (Matrix.rank_le_card_height _) rank)
  have evalPair {m : ℕ} (q g : Poly k m) (p y : Vec k m) :
      (jacobian ![q,g] p) *ᵥ y=![y ⬝ᵥ gradientAt q p,y ⬝ᵥ gradientAt g p] := by
    funext i
    fin_cases i <;> exact dotProduct_comm ..
  have killed : A v=0 := by
    change jacobian ![Q,G] v *ᵥ v=0
    rw [evalPair,ternaryDirection_scalar (homogeneous_linearPullback I (cubicPolar_homogeneous hom h)) qv,
      ternaryDirection_scalar (homogeneous_linearPullback I hom) gv]
    exact funext fun i ↦ by fin_cases i <;> rfl
  let c : Vec k 2 := ![-(V ⬝ᵥ gradientAt F h),0]
  obtain ⟨P,np,degree,test⟩ := fourPolar_lineOffsetPolynomial hom noSpace A D c sur v nv killed
  refine ⟨P,np,degree,?_⟩
  rintro z ⟨x,line⟩
  let y := Fin.append x z
  have span (t : k) : y+t • V=Fin.append (x+t • v) z := by
    change Fin.append x z+t • I v=Fin.append (x+t • v) z
    rw [←ternaryAppend x z,←I.map_smul,←ternaryAppend (x+t • v) z,I.map_add]
    change I x+_+I (t • v)=I x+I (t • v)+_
    abel
  obtain ⟨_,_,first,second⟩ := fourPolar_endpointLineConstraints hom y h V (fun t ↦ span t ▸ line t)
  have pulled (f : Poly k (3+s)) (a) : a ⬝ᵥ gradientAt (linearPullback I f) v=I a ⬝ᵥ gradientAt f V := by
    change dot a (gradientAt (linearPullback I f) v)=dot (I a) (gradientAt f (I v))
    rw [←eval_polar_eq_dot_gradient,polar_linearPullback,eval_linearPullback,eval_polar_eq_dot_gradient]
  have agree : A x=L (I x) := by
    change jacobian ![Q,G] v *ᵥ x=jacobian ![polar F h,F] V *ᵥ (I x)
    rw [evalPair,evalPair,pulled (polar F h),pulled F]
  apply test z
  refine ⟨x,?_,fun t ↦ (line t).1⟩
  rw [agree,show D z=L (ternaryTail k s z) from rfl,←L.map_add,ternaryAppend]
  change (jacobian ![polar F h,F] V) *ᵥ y=c
  rw [evalPair,first,second]

/-- A bounded-degree polynomial removes every offset with a geometric affine
line, once the ternary direction has proper, transverse infinity. -/
theorem fourPolar_ternaryLineFreeOffsets :
    ∃ d : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
      (s : ℕ) (F : Poly k (3+s)) (h : Vec k (3+s)), F.IsHomogeneous 3 →
      (∀ U : Submodule k (Vec k (3+s)),finrank k U=s+1 → ∃ w∈U,eval w F≠0) →
      let I := fourPolarTernaryHead k s
      let q := linearPullback I (polar F h)
      let f := linearPullback I F
      dimAtMost {v | eval v q=0 ∧ eval v f=0} 1 → singularCI ![q,f]⊆{0} →
      ∃ E : Poly k s,E≠0 ∧ E.totalDegree≤d ∧ ∀ z : Vec k s,eval z E≠0 →
        ∀ x v : Vec k 3,v≠0 → ¬∀ t : k,eval (Fin.append (x+t • v) z) F=0 ∧
          eval (Fin.append (x+t • v) z+h) F=0 := by
  obtain ⟨C,_,bound⟩ := finiteConstructible_card 7 3
  let M := ⌈C⌉₊
  refine ⟨3*(M*3),?_⟩
  intro k _ _ _ _ s F h hom noSpace I q f dim smooth
  let S := {v : Vec k 3 | eval v q=0 ∧ eval v f=0}
  let S₀ (i : Fin 3) := {v∈S | v i=1}
  have qhom := homogeneous_linearPullback I (cubicPolar_homogeneous hom h)
  have fhom := homogeneous_linearPullback I hom
  have finite (i) : (S₀ i).Finite := finiteChart_of_dimAtMost_one S dim (fun t x hx ↦ by
    change eval (t • x) q=0 ∧ eval (t • x) f=0
    rw [qhom.eval_smul,fhom.eval_smul,hx.1,hx.2,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩) i
  let T (i) := (finite i).toFinset
  have size (i) : (T i).card≤M := by
    let U : Chart k 3 := ⟨[q,f,X i-1],[]⟩
    have bounded : U.bounded 3 := by
      refine ⟨by simp [U],?_⟩
      intro P hp
      rcases (show P=q ∨ P=f ∨ P=X i-1 by simpa [U] using hp) with rfl|rfl|rfl
      · exact qhom.totalDegree_le.trans (by decide)
      · exact fhom.totalDegree_le
      · exact (totalDegree_sub ..).trans (max_le (by simp) (by simp))
    have sets : S₀ i=U.carrier := by ext v;simp [S₀,S,U,Chart.carrier,sub_eq_zero,and_assoc]
    have card := (bound k _ (sets ▸ Chart.complexity_carrier bounded) (finite i)).2
    rw [Set.ncard_eq_toFinset_card _ (finite i)] at card
    exact Nat.cast_le.mp (card.trans (Nat.le_ceil C))
  have source (i : Fin 3) (v : T i) :
      ∃ P : Poly k s,P≠0 ∧ P.totalDegree≤3 ∧ ∀ z : Vec k s,
        (∃ x : Vec k 3, ∀ t : k,eval (Fin.append (x+t • v.val) z) F=0 ∧ eval (Fin.append (x+t • v.val) z+h) F=0) →
          eval z P=0 := by
    have mem := (finite i).mem_toFinset.mp v.property
    have nv : v.val≠0 := fun zero ↦ zero_ne_one ((congrFun zero i).symm.trans mem.2)
    exact ternaryDirection_offset hom h noSpace v.val nv mem.1.1 mem.1.2 smooth
  choose P nz deg detect using source
  let E := ∏ i : Fin 3,∏ v : T i,P i v
  refine ⟨E,Finset.prod_ne_zero_iff.mpr (fun i _ ↦ Finset.prod_ne_zero_iff.mpr (fun v _ ↦ nz i v)),?_,?_⟩
  · apply (totalDegree_finsetProd ..).trans
    apply (Finset.sum_le_sum (fun i _ ↦ (totalDegree_finsetProd ..).trans
      ((Finset.sum_le_sum (fun v _ ↦ deg i v)).trans (show ∑ _ : T i,3≤M*3 by simpa using Nat.mul_le_mul_right 3 (size i))))).trans
    simp
  rintro z good x v nv line
  obtain ⟨i,nonzero⟩ := Function.ne_iff.mp nv
  change v i≠0 at nonzero
  let w := (v i)⁻¹ • v
  have normalized : w i=1 := inv_mul_cancel₀ nonzero
  have along (t : k) : eval (Fin.append (x+t • w) z) F=0 ∧ eval (Fin.append (x+t • w) z+h) F=0 := by
    rw [show t • w=(t*(v i)⁻¹) • v from smul_smul ..]
    exact line _
  have same (t : k) : Fin.append x z+t • I w=Fin.append (x+t • w) z := by
    rw [←ternaryAppend x z,←I.map_smul,←ternaryAppend (x+t • w) z,I.map_add]
    change I x+_+I (t • w)=I x+I (t • w)+_
    abel
  obtain ⟨wf,wq,_,_⟩ := fourPolar_endpointLineConstraints hom (Fin.append x z) h (I w) (fun t ↦ same t ▸ along t)
  have mem : w∈S₀ i := ⟨⟨(eval_linearPullback ..).trans wq,(eval_linearPullback ..).trans wf⟩,normalized⟩
  let u : T i := ⟨w,(finite i).mem_toFinset.mpr mem⟩
  have contradict := detect i u z ⟨x,along⟩
  apply good
  change eval z (∏ i : Fin 3,∏ v : T i,P i v)=0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_prod];exact Finset.prod_eq_zero (Finset.mem_univ u) contradict)

end DimensionGrowth
