/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFrequencyCut
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayExceptionalBound
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Descent of the free-scalar support to the original grid, with an
optional additional linear condition on the two original normal frequencies. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Submodule
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {m : ℕ}

theorem matrix_map_direction (P : Pencil k m) {K : Type} [Field K] (ι : k →+* K) (q : Vec k 2) :
    (P.mapCoefficients ι).matrix (extendVec ι q)=(P.matrix q).map ι := by
  ext i j
  change ι (q 0)*ι (P.M₀ i j)+ι (q 1)*ι (P.M₁ i j)=ι (q 0*P.M₀ i j+q 1*P.M₁ i j)
  rw [map_add,map_mul,map_mul]

private theorem annihilator_sub_ker (A : Mat k m) (sym : A.IsSymm) (W : Submodule k (Vec k m)) (range : A.mulVecLin.range≤W) :
    coordinateAnnihilator W≤A.mulVecLin.ker := by
  intro x hx
  funext i
  have zero := (mem_coordinateAnnihilator _ _).mp hx (A *ᵥ Pi.single i 1) (range ⟨_,rfl⟩)
  rw [mulVec_single_one,dotProduct_comm] at zero
  have row : A.col i=A i := funext fun j ↦ sym.apply i j
  change A i ⬝ᵥ x=0
  rwa [row] at zero

theorem freeRayGrid_support (m : ℕ) : ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (_card : 3≤Fintype.card k) (F : Poly k (m+2))
    (_hom : F.IsHomogeneous 3) (P : Pencil k m) (_reg : P.regular)
    (_model : ∀ z,eval z F=quad (P.matrix (back z)) (front z)+dot (fun i ↦ eval (back z) (P.b i)) (front z)+eval (back z) P.C)
    (q : Vec k 2) (_nq : q≠0) (W : Submodule k (Vec k m)) (_range : (P.matrix q).mulVecLin.range≤W)
    (b : Vec k m) (cut : Bool), ∃ S : Set (Vec (Alg k) ((m+2)+(m+2))),
    complexity S B ∧ codimAtLeast S (2*(m-finrank k W)+(if cut then 1 else 0)) ∧
    ∀ (h w : Vec k (m+2)), q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0 →
      front (n:=2) (gradientAt F h)∈W → w∈freeRayFrequencySpace W q b cut → geomGrid S (Fin.append h w) := by
  let n := m+2
  let N := n+n
  let B₁ := N+(N+1)
  let B₂ := N+(n+(n+1)+1)
  refine ⟨B₁+B₂+B₁*B₂,?_⟩
  intro k _ _ _ _ card F hom P reg model q nq W range b cut
  let ι := algebraMap k (Alg k)
  let E := P.mapCoefficients ι
  let q' := extendVec ι q
  let W' := baseSpace W
  let T := coordinateAnnihilator W'
  let b' := extendVec ι b
  let V := freeRayFrequencySpace W' q' b' cut
  have nq' : q'≠0 := fun zero ↦ nq (funext fun i ↦ ι.injective (by simpa [q',extendVec] using congrFun zero i))
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  have sub : T≤(E.matrix q').mulVecLin.ker := by
    change coordinateAnnihilator (baseSpace W)≤_
    rw [←baseSpace_coordinateAnnihilator]
    apply span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have van : (P.matrix q) *ᵥ x=0 := annihilator_sub_ker (P.matrix q) ((P.sym₀.smul _).add (P.sym₁.smul _)) W range hx
    change (E.matrix q') *ᵥ extendVec ι x=0
    rw [matrix_map_direction]
    funext i
    exact (ι.map_mulVec _ _ i).symm.trans (by rw [van]; exact map_zero ι)
  have split (x : Vec (Alg k) m) (t : Vec (Alg k) 2) := P.splitModel_baseChange card hom model ι (Fin.append x t)
  have head (x : Vec (Alg k) m) (t : Vec (Alg k) 2) : front (n:=2) (Fin.append x t)=x := funext (Fin.append_left x t)
  have tail (x : Vec (Alg k) m) (t : Vec (Alg k) 2) : back (m:=m) (Fin.append x t)=t := funext (Fin.append_right x t)
  simp only [head,tail] at split
  have joint := freeRayJoint_dimension (geometric F) (hom.map ι) E (P.regular_mapCoefficients reg ι) split q' T sub
    (V : Set (Vec (Alg k) (m+2))) (quadricZeroCentre_linearSpace_complexity V) (freeRayFrequency_dimension W' q' nq' b' cut)
  have dW : finrank (Alg k) W'=finrank k W := baseSpace_finrank W
  have dims := coordinateAnnihilator_rank W'
  change finrank (Alg k) W'+finrank (Alg k) T=m at dims
  let score := if cut then 1 else 0
  have num : ((m+2)+(m+2))-(2*(m-finrank k W)+score)=2+(m-finrank (Alg k) T)+(finrank (Alg k) W'+(if cut then 1 else 2)) := by
    cases cut <;> simp [score] <;> omega
  refine ⟨_,joint.1,Or.inr ⟨by cases cut <;> simp <;> omega,?_⟩,?_⟩
  · rw [show (2*(m-finrank k W)+(if cut then 1 else 0))=2*(m-finrank k W)+score from rfl,num]
    exact affineDim_le_of_dimAtMost joint.2
  intro h w apart disp freq
  have extend {x : Vec k m} (hx : x∈W) : extendVec ι x∈W' := subset_span ⟨x,hx,rfl⟩
  have grad : gradientAt (geometric F) (extendVec ι h)=extendVec ι (gradientAt F h) := by
    funext i
    change eval (extendVec ι h) (pderiv i (MvPolynomial.map ι F))=ι (eval h (pderiv i F))
    rw [pderiv_map,MvPolynomial.map_eval]; rfl
  have H : extendVec ι h∈freeRayShifts (geometric F) q' T := by
    constructor
    · exact (show _=ι (q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0) by rw [map_sub,map_mul,map_mul]) ▸
        ((map_ne_zero ι).mpr apart)
    · rw [show coordinateAnnihilator T=W' from coordinateAnnihilator_involutive W',grad]; exact extend disp
  have win := (mem_freeRayFrequencySpace W q b cut w).mp freq
  have dotMap {s : ℕ} (v l : Vec k s) : dot (extendVec ι v) (extendVec ι l)=ι (dot v l) := by simp [dot,extendVec,map_sum,map_mul]
  have Vmem : extendVec ι w∈V := by
    refine (mem_freeRayFrequencySpace W' q' b' cut _).mpr ⟨extend win.1,?_⟩
    intro yes
    have test := congrArg ι (win.2 yes)
    simp only [map_sub,map_div₀,map_ofNat,map_zero] at test
    change dot (extendVec ι (back (m:=m) w)) (extendVec ι q)-dot (extendVec ι b) (extendVec ι (front (n:=2) w))/2=0
    simpa only [dotMap] using test
  have splitPair : extendVec ι (Fin.append h w)=Fin.append (extendVec ι h) (extendVec ι w) := by
    funext i; cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  change front (n:=m+2) (extendVec ι (Fin.append h w))∈_ ∧ back (m:=m+2) (extendVec ι (Fin.append h w))∈_
  rw [splitPair,show front (n:=m+2) (Fin.append (extendVec ι h) (extendVec ι w))=extendVec ι h from funext (Fin.append_left _ _),
    show back (m:=m+2) (Fin.append (extendVec ι h) (extendVec ι w))=extendVec ι w from funext (Fin.append_right _ _)]
  exact ⟨H,Vmem⟩

end DimensionGrowth.Pencil
