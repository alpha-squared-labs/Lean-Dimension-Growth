/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeFrequencyDimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
public import DimensionGrowth.Statements.FiniteModels
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Uniform constructibility and joint dimensions of the compatible
and dual-zero frequency loci over a Hessian displacement stratum. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

@[expose] def oppositeFrequencyLocus (F : Poly k n) (S : Set (Vec k n)) (full : Bool) : Set (Vec k (n+n)) :=
  {z | front z ∈ S ∧ ∃ u, hessian F (front z) *ᵥ u = back z ∧ (full=true → quad (hessian F (front z)) u=0)}

omit [Field k] in
private theorem front_pair {s t : ℕ} (x : Vec k s) (y : Vec k t) : front (Fin.append x y)=x := funext fun _ ↦ Fin.append_left ..
omit [Field k] in
private theorem back_pair {s t : ℕ} (x : Vec k s) (y : Vec k t) : back (Fin.append x y)=y := funext fun _ ↦ Fin.append_right ..

/-- The extra full-level test is a cubic equation in the displacement
and a preimage of the frequency. All presentations precede the field
and all entries of the homogeneous cubic. -/
theorem oppositeFrequencyLocus_complexity (n b : ℕ) : ∃ c, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (F : Poly k n) (S : Set (Vec k n)) (full : Bool), F.IsHomogeneous 3 → complexity S b →
      complexity (oppositeFrequencyLocus F S full) c := by
  let N := n+n
  let a := N+b
  let d := N+3+1
  obtain ⟨c,image⟩ := parametrizedImage_complexity N 0 N (a+d+a*d) 2
  refine ⟨c,?_⟩
  intro k _ _ F S full hom cS
  let first : Vec k N →ₗ[k] Vec k n := LinearMap.funLeft k k (Fin.castAdd n)
  let Y (i : Fin n) : Poly k N := ∑ j,rename (Fin.castAdd n) (pderiv i (pderiv j F))*X (j.natAdd n)
  let Q : Poly k N := ∑ i,X (i.natAdd n)*Y i
  let U : Chart k N := ⟨if full then [Q] else [],[]⟩
  let T := (first ⁻¹' S) ∩ U.carrier
  let B := Fin.append (fun i : Fin n ↦ X (i.castAdd n)) Y
  let p (i : Fin N) : Poly k (N+0) := rename (Fin.castAdd 0) (B i)
  have dy (i) : (Y i).IsHomogeneous 2 := by
    apply IsHomogeneous.sum
    intro j _
    have g : (pderiv i (pderiv j F)).IsHomogeneous 1 := hom.pderiv.pderiv
    exact (IsHomogeneous.rename_isHomogeneous g).mul (isHomogeneous_X k _)
  have dq : Q.IsHomogeneous 3 := IsHomogeneous.sum _ _ 3 fun i _ ↦ (isHomogeneous_X k _).mul (dy i)
  have deg (i) : (p i).totalDegree ≤ 2 := by
    apply (totalDegree_rename_le ..).trans
    cases i using Fin.addCases with
    | left i => simp [B]
    | right i => rw [show B (i.natAdd n)=Y i from Fin.append_right ..]; exact (dy i).totalDegree_le
  have hu : U.bounded 3 := by cases full <;> simp [U,Chart.bounded,dq.totalDegree_le]
  have cx := (complexity_linearPullback first cS).inter (Chart.complexity_carrier hu)
  have form (x : Vec k N) (i : Fin n) : eval x (Y i)=(hessian F (front x) *ᵥ back x) i := by
    simp [Y,hessian,Matrix.mulVec,dotProduct,back,eval_rename]
    rfl
  have qval (x : Vec k N) : eval x Q=quad (hessian F (front x)) (back x) := by
    simp only [Q,map_sum,map_mul,eval_X,form]; rfl
  have on (x : Vec k N) : x∈T ↔ front x∈S ∧ (full=true → quad (hessian F (front x)) (back x)=0) := by
    have head : first x=front x := rfl
    cases full <;> simp [T,U,Chart.carrier,head,qval]
  have coords (x : Vec k N) : (fun i ↦ eval (Fin.append x (Fin.elim0 : Vec k 0)) (p i)) =
      Fin.append (front x : Vec k n) (hessian F (front x) *ᵥ back x) := by
    have fix : Fin.append x (Fin.elim0 : Vec k 0) ∘ Fin.castAdd 0=x := funext fun j ↦ Fin.append_left ..
    funext i
    simp only [p,eval_rename,fix]
    cases i using Fin.addCases <;> simp [B,form,front,-Fin.natAdd_eq_addNat]
  have represent : oppositeFrequencyLocus F S full=parametrizedImage T p := by
    ext z
    constructor
    · rintro ⟨base,u,pre,level⟩
      let x := Fin.append (front (m:=n) z) u
      have hx : x∈T := (on x).mpr (by simpa [x,front_pair,back_pair] using And.intro base level)
      exact ⟨x,hx,Fin.elim0,(coords x).trans (by simp only [x,front_pair,back_pair,pre]; exact Fin.append_castAdd_natAdd)⟩
    · rintro ⟨x,hx,t,rfl⟩
      have hzero : t=Fin.elim0 := Subsingleton.elim ..
      subst t
      rw [coords]
      obtain ⟨base,level⟩ := (on x).mp hx
      exact ⟨by simpa only [front_pair] using base,back x,by rw [front_pair,back_pair],by simpa only [front_pair] using level⟩
  rw [represent]
  exact image k T p cx deg

private theorem incidence_over_first [IsAlgClosed k] {d e : ℕ} (Z : Set (Vec k (n+n))) (cz : ∃ b,complexity Z b)
    (S : Set (Vec k n)) (hd : dimAtMost S d) (base : ∀ z∈Z, front z∈S)
    (slices : ∀ h : Vec k n, dimAtMost {v | Fin.append h v∈Z} e) : dimAtMost Z (d+e:ℕ) := by
  let f (i : Fin n) : Poly k (n+n) := X (i.castAdd n)
  have fib (h : Vec k n) : dimAtMost {z | z∈Z ∧ ∀ i, eval z (f i)=h i} e := by
    let T := {v | Fin.append h v∈Z}
    let P : Fin (n+n) → Poly k (n+0) := Fin.append (fun i ↦ C (h i)) (fun i ↦ X (i.castAdd 0))
    have sub : {z | z∈Z ∧ ∀ i,eval z (f i)=h i} ⊆ parametrizedImage T P := by
      rintro z ⟨hz,fixed⟩
      have head : front z=h := by
        change (fun i : Fin n ↦ z (i.castAdd n))=h
        simpa only [f,eval_X] using funext fixed
      have repr : Fin.append h (back (m:=n) z)=z := head ▸ Fin.append_castAdd_natAdd
      refine ⟨back z,show Fin.append h (back (m:=n) z)∈Z by rwa [repr],Fin.elim0,?_⟩
      apply Eq.trans _ repr
      funext i
      cases i using Fin.addCases <;> simp [P,-Fin.natAdd_eq_addNat]
    exact dimAtMost_of_affineDim_le _ ((affineDim_mono sub).trans ((parametrizedImage_dimension T P).trans (by
      simpa only [T,Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost (slices h))))
  have coord (z : Vec k (n+n)) : (fun i ↦ eval z (f i)) = (front z : Vec k n) :=
    funext fun i ↦ MvPolynomial.eval_X (i.castAdd n)
  have sub : (fun (z : Vec k (n+n)) i ↦ eval z (f i)) '' Z ⊆ S := by
    rintro _ ⟨z,hz,rfl⟩
    exact (congrArg (· ∈ S) (coord z)).mpr (base z hz)
  apply dimAtMost_of_affineDim_le
  apply (constructible_fibre_dimension Z cz f fib).trans
  have hi := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost hd)
  rw [Nat.cast_add]
  simpa [add_comm] using add_le_add hi (le_refl (e:WithBot ℕ∞))

/-- Joint ordinary and full-even codimensions in the original h,l
parameters, given the corresponding displacement rank stratum. -/
theorem oppositeFrequencyLocus_codim [IsAlgClosed k] [NeZero (2:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (S : Set (Vec k n)) {m i b : ℕ} (positive : 0<m) (rank : ∀ h∈S,(hessian F h).rank=m)
    (cS : complexity S b) (thin : codimAtLeast S i) (full : Bool) :
    codimAtLeast (oppositeFrequencyLocus F S full) (i+(n-m)+(if full then 1 else 0)) := by
  obtain ⟨c,complex⟩ := oppositeFrequencyLocus_complexity n b
  by_cases empty : S=∅
  · subst S
    exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.1)
  obtain ⟨h₀,hbase⟩ := Set.ne_empty_iff_nonempty.mp empty
  obtain ⟨inc,dim⟩ := thin.resolve_left empty
  have mr := (rank h₀ hbase).symm.le.trans (hessian F h₀).rank_le_width
  let e := if full then m-1 else m
  have fibres (h : Vec k n) : dimAtMost {v | Fin.append h v∈oppositeFrequencyLocus F S full} e := by
    by_cases ok : h∈S
    · have hr := rank h ok
      cases full with
      | false =>
        apply dimAtMost_of_affineDim_le
        apply (affineDim_mono (T:=(hessian F h).mulVecLin.range) ?_).trans
        · rw [subspace_affineDim,finrank_range_mulVecLin,hr]; rfl
        · rintro v ⟨_,u,pre,_⟩; exact ⟨u,show hessian F h *ᵥ u=v by simpa only [front_pair,back_pair] using pre⟩
      | true =>
        apply dimAtMost_subset (T:=oppositeDualZero (hessian F h))
        · rintro v ⟨_,u,pre,level⟩
          exact ⟨u,by simpa only [front_pair,back_pair] using pre,by simpa only [front_pair] using level rfl⟩
        · simpa only [hr,e,ite_true] using oppositeDualZero_dimension (hessian F h) (hessian_isSymm ..) (hr ▸ positive)
    · left
      exact Set.eq_empty_iff_forall_notMem.mpr (fun _ hz ↦ ok (by simpa only [front_pair] using hz.1))
  have d := incidence_over_first (oppositeFrequencyLocus F S full) ⟨c,complex k F S full hom cS⟩ S
    (dimAtMost_of_affineDim_le S dim) (fun _ hz ↦ hz.1) fibres
  refine Or.inr ⟨by cases full <;> simp <;> omega,?_⟩
  have eq : n-i+e=n+n-(i+(n-m)+(if full then 1 else 0)) := by cases full <;> simp [e] <;> omega
  exact (affineDim_le_of_dimAtMost d).trans_eq (by rw [eq])

end DimensionGrowth
