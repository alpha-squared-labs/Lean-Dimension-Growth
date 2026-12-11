/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayDisplacement
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundSpace
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayGridSupport
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFreeSupport

/-! Transfer the transverse displacement and independent frequency
conditions to one bounded joint support on the original residue grid. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {m : ℕ}

private theorem joint_from_shifts [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k (m+2)) (hom : F.IsHomogeneous 3) (q : Vec k 2) (T : Submodule k (Vec k m))
    (shifts : dimAtMost (freeRayShifts F q T) ((2+(m-finrank k T):ℕ):ℤ))
    (V : Set (Vec k (m+2))) {v b : ℕ} (cxV : complexity V b) (dimV : dimAtMost V v) :
    let N := (m+2)+(m+2)
    let B := N+(N+1)
    let C := N+b
    let S := {z : Vec k ((m+2)+(m+2)) | front (n:=m+2) z∈freeRayShifts F q T ∧ back (m:=m+2) z∈V}
    complexity S (B+C+B*C) ∧ dimAtMost S ((2+(m-finrank k T)+v:ℕ):ℤ) := by
  intro N B C S
  let H : Vec k N →ₗ[k] Vec k (m+2) := LinearMap.funLeft k k (Fin.castAdd (m+2))
  let W : Vec k N →ₗ[k] Vec k (m+2) := LinearMap.funLeft k k (Fin.natAdd (m+2))
  have shift := shiftChart F hom q T
  have cx := (complexity_linearPullback H shift).inter (complexity_linearPullback W cxV)
  refine ⟨cx,?_⟩
  apply incidence_dimension_over_head (a:=2+(m-finrank k T)) (d:=v) S cx _ shifts (fun _ h ↦ h.1)
  intro h
  apply dimAtMost_subset _ dimV
  intro w pair
  have eq : back (m:=m+2) (Fin.append h w)=w := funext fun i ↦ Fin.append_right _ _ i
  exact eq ▸ pair.2


theorem deletedRayGrid_support (m : ℕ) : ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (_card : 3≤Fintype.card k) (F : Poly k (m+2))
    (_hom : F.IsHomogeneous 3) (P : Pencil k m) (_full : effective F=m+2)
    (_model : ∀ z,eval z F=quad (P.matrix (back z)) (front z)+dot (fun i ↦ eval (back z) (P.b i)) (front z)+eval (back z) P.C)
    (q : Vec k 2) (_nq : q≠0) (W : Submodule k (Vec k m)) (_range : (P.matrix q).mulVecLin.range≤W) (_output : (fun i ↦ eval q (P.b i))∈W)
    (b : Vec k m) (cut : Bool), ∃ S : Set (Vec (Alg k) ((m+2)+(m+2))),
    complexity S B ∧ codimAtLeast S (2*(m-finrank k W)+(if cut then 1 else 0)) ∧
    ∀ (h w : Vec k (m+2)), q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0 →
      front (n:=2) (gradientAt F h)∈W → w∈freeRayFrequencySpace W q b cut → geomGrid S (Fin.append h w) := by
  let n := m+2
  let N := n+n
  let B₁ := N+(N+1)
  let B₂ := N+(n+(n+1)+1)
  refine ⟨B₁+B₂+B₁*B₂,?_⟩
  intro k _ _ _ _ card F hom P full model q nq W range output b cut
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
  let D := splitEndpointCoordinates (Alg k) m 2
  have frame : E.hasModel (geometric F) := ⟨D.toLinearMap,D.surjective,fun x ↦ by
    have eq := split (D x).1 (D x).2
    change eval (D.symm (D x)) (geometric F)=_ at eq
    rwa [D.symm_apply_apply] at eq⟩
  have active := commonRadical_output E frame ((effective_baseChange F).trans full)
  have gq : (fun i ↦ eval q' (E.b i))=extendVec ι (fun i ↦ eval q (P.b i)) := by
    funext i;exact (MvPolynomial.map_eval ι q (P.b i)).symm
  have atQ (w : Vec (Alg k) m) (hw : w∈T) : eval q' (radicalOutput E w)=0 := by
    rw [output_eval,gq]
    change _ ⬝ᵥ w=0
    rw [dotProduct_comm]
    exact (mem_coordinateAnnihilator _ _).mp hw _ (show extendVec ι (fun i ↦ eval q (P.b i))∈W' from subset_span ⟨_,output,rfl⟩)
  have shifts := freeRayShifts_dimension (hom.map ι) E split active q' T sub atQ
  have joint := joint_from_shifts (geometric F) (hom.map ι) q' T shifts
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

end DimensionGrowth.RegularRadical
