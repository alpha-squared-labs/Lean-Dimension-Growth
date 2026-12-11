/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourCentres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericLevels
import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointEndpointBoundary
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Outside the marked plane the projected conic has at most one
projective zero. A zero endpoint therefore puts its mate's output and
the normal frequency in a two-parameter family at fixed displacement. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour

variable {K : Type} [Field K]

/-- The rays of projective zeroes off the marked plane lie in the
projection of its one-dimensional kernel to the mixed coordinates. -/
theorem projectedZeroRay (M : NormalForms K 4 4) (e : Vec K 4 ≃ₗ[K] Vec K 4)
    (J : Vec K 3 →ₗ[K] Vec K 4) (A : Mat K 3) (N : Matrix (Fin 4) (Fin 5) K)
    (onto : Function.Injective Nᵀ.mulVecLin)
    (output : ∀ x,M.mapValue (e x)=N.mulVecLin (planeConicFiveValues A x))
    (marked : ∀ x,(e.symm x) 0=0 ↔ x∈J.range) :
    ∃ w : Vec K 4,(M.base \ linearPoints J.range).Finite ∧
      (∀ x,x∉J.range → M.mapValue x=0 → x∈K ∙ w) ∧
      LinePoint.externalRays M J.range⊆(K ∙ w : Set (Vec K 4)) := by
  obtain ⟨_,d,_,ker⟩ := projectionKernel N onto
  let w := e (Fin.tail d)
  let L := K ∙ w
  have zeros (x : Vec K 4) (off : x∉J.range) (zero : M.mapValue x=0) : x∈L := by
    let y := e.symm x
    have live : y 0≠0 := fun h ↦ off ((marked x).mp h)
    have mem : planeConicFiveValues A y∈N.mulVecLin.ker := by
      change N.mulVecLin (planeConicFiveValues A y)=0
      rw [←output,e.apply_symm_apply,zero]
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ker ▸ mem)
    have tail : a • Fin.tail d=y 0 • y := funext fun i ↦ congrFun eq i.succ
    have inside : y∈K ∙ Fin.tail d := (Submodule.smul_mem_iff _ live).mp (Submodule.mem_span_singleton.mpr ⟨a,tail⟩)
    obtain ⟨r,eqr⟩ := Submodule.mem_span_singleton.mp inside
    exact Submodule.mem_span_singleton.mpr
      ⟨r,by rw [show w=e (Fin.tail d) from rfl,←map_smul,eqr,e.apply_symm_apply]⟩
  have bound : finrank K L≤1 := by
    by_cases zero : w=0
    · change finrank K (K ∙ w)≤1
      rw [zero,Submodule.span_zero_singleton,finrank_bot]
      decide
    · exact (finrank_span_singleton zero).le
  have link : M.base \ linearPoints J.range⊆linearPoints L := fun x hx ↦ zeros x.rep hx.2 hx.1
  refine ⟨w,(linearPoints_subsingleton_of_small_rank L bound).finite.subset link,zeros,?_⟩
  intro x hx
  obtain ⟨p,mem⟩ := Set.mem_iUnion.mp hx
  have incl : p.val.submodule≤L := p.val.submodule_eq ▸ (Submodule.span_singleton_le_iff_mem ..).mpr
    (show p.val.rep∈L from link p.property)
  exact incl mem

private def boundaryPolys (M : NormalForms K 4 4) (w : Vec K 4) (sign : K) :
    Fin (4+4) → Poly K (4+2) :=
  let p (i : Fin 4) : Poly K (4+2) := X (i.castAdd 2)
  let x (i : Fin 4) := C (w i)*X ((0:Fin 2).natAdd 4)+C sign*p i
  Fin.append p (fun i ↦ X ((1:Fin 2).natAdd 4)*aeval x (M.outputs i))

private theorem boundaryPolys_degree (M : NormalForms K 4 4) (w : Vec K 4) (sign : K) :
    ∀ i,(boundaryPolys M w sign i).totalDegree≤3 := by
  intro i
  cases i using Fin.addCases with
  | left j => simp [boundaryPolys]
  | right j =>
      rw [show boundaryPolys M w sign (j.natAdd 4)=_ from Fin.append_right ..]
      apply (totalDegree_mul ..).trans
      rw [totalDegree_X]
      change 1+_≤1+2
      apply Nat.add_le_add_left
      apply (totalDegree_aeval_le (D:=1) (M.outputs j) ?_).trans
      · simpa only [mul_one] using (M.quadratic j).totalDegree_le
      intro u _
      apply (totalDegree_add ..).trans
      apply max_le <;> exact (totalDegree_mul ..).trans (by simp [totalDegree_C,totalDegree_X])

private theorem boundaryPolys_point (M : NormalForms K 4 4) (w p x : Vec K 4) (s c : K)
    (hx : x∈K ∙ w) :
    Fin.append p (c • M.mapValue (x+s • p))∈parametrizedImage Set.univ (boundaryPolys M w s) := by
  obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp hx
  refine ⟨p,Set.mem_univ _,![t,c],funext fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left i => simp [boundaryPolys]
  | right i =>
      simp only [boundaryPolys,Fin.append_right,map_mul,eval_X,Matrix.cons_val_one]
      congr 1
      change aeval (R:=K) (Fin.append p ![t,c]) (aeval _ _) = _
      rw [comp_aeval_apply,aeval_eq_eval]
      apply congrArg (fun u : Vec K 4 ↦ eval u (M.outputs i))
      funext j
      simp only [aeval_eq_eval,map_add,map_mul,eval_C,eval_X,Fin.append_left,Fin.append_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Matrix.cons_val_zero]
      rw [←eq]
      exact congrArg (·+s*p j) (mul_comm _ _)

/-- A single surviving ray gives a bounded codimension-two support
for one zero endpoint and a bounded codimension-six support for two. -/
theorem zeroEndpointSupports :
    ∃ b,∀ (K : Type) [Field K] [IsAlgClosed K] (M : NormalForms K 4 4) (w : Vec K 4),
      ∃ S T : Set (Vec K (4+4)),complexity S b ∧ complexity T b ∧
        codimAtLeast S 2 ∧ codimAtLeast T 6 ∧
        (∀ (p x : Vec K 4) (c : K),x∈K ∙ w →
          Fin.append p (c • M.mapValue (x+p))∈S ∧ Fin.append p (c • M.mapValue (x-p))∈S) ∧
        (∀ p,p∈K ∙ w → Fin.append p (0 : Vec K 4)∈T) := by
  obtain ⟨b,size⟩ := parametrizedImage_complexity 4 2 8 5 3
  refine ⟨max (b+b) 18,?_⟩
  intro K _ _ M w
  let F (s : K) := boundaryPolys M w s
  let S (s : K) := parametrizedImage Set.univ (F s)
  let L := K ∙ Fin.append w (0 : Vec K 4)
  let A : Chart K 4 := ⟨[],[]⟩
  have all : complexity (Set.univ : Set (Vec K 4)) 5 := by
    exact ⟨by decide,[A],by simp,by simp [A,Chart.bounded],by simp [A,Chart.carrier]⟩
  have bound (s : K) : complexity (S s) b := size K _ _ all (boundaryPolys_degree M w s)
  have cod (s : K) : codimAtLeast (S s) 2 := Or.inr ⟨by decide,
    (parametrizedImage_dimension Set.univ (F s)).trans_eq (by rw [affineDim_univ];decide)⟩
  have line : finrank K L≤1 := by
    let u := Fin.append w (0 : Vec K 4)
    by_cases zero : u=0
    · change finrank K (K ∙ u)≤1
      rw [zero,Submodule.span_zero_singleton,finrank_bot]
      decide
    · exact (finrank_span_singleton zero).le
  have dL : codimAtLeast (L : Set (Vec K (4+4))) 6 := by
    refine Or.inr ⟨by decide,?_⟩
    rw [subspace_affineDim]
    exact_mod_cast line.trans (by decide : 1≤4+4-6)
  refine ⟨S 1∪S (-1),L,(complexity_union_add (bound 1) (bound (-1))).enlarge (le_max_left ..),
    (quadricZeroCentre_linearSpace_complexity L).enlarge (le_max_right ..),
    codimAtLeast_union (cod 1) (cod (-1)),dL,?_,?_⟩
  · intro p x c hx
    exact ⟨Or.inl (by simpa only [one_smul] using boundaryPolys_point M w p x 1 c hx),
      Or.inr (by simpa only [neg_one_smul,sub_eq_add_neg] using boundaryPolys_point M w p x (-1) c hx)⟩
  · intro p hp
    obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp hp
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c,funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left i => simpa only [Pi.smul_apply,Fin.append_left] using congrFun eq i
    | right i =>
        change c*Fin.append w (0 : Vec K 4) (i.natAdd 4)=Fin.append p (0 : Vec K 4) (i.natAdd 4)
        simp only [Fin.append_right,Pi.zero_apply,mul_zero]

end DimensionGrowth.PlaneConicFour
