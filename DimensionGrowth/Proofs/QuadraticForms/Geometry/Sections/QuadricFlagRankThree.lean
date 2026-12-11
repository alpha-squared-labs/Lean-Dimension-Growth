/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneSingularHessians
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! Descent at transverse rank three. Two independent radical polars
give a member of rank at least two on the three normal coordinates.
Its critical locus costs two normal coordinates. Elsewhere the normal
derivatives cut a further affine condition in each radical fibre. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] {n R : ℕ}

/-- Within a fixed normal fibre outside H, every singular difference
is annihilated by the Hessian at the chosen base point of that fibre. -/
theorem normalFlag_singularDifference_hessian {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) {p x : Vec k n}
    (hp : p ∈ singularCone F) (hx : x ∈ singularCone F) (out : p ∉ H) (same : x-p ∈ S) :
    x-p ∈ A ⊓ (hessian F p).mulVecLin.ker := by
  have ha := normalFlag_singularDifference hom flag hp hx out same
  refine ⟨ha,?_⟩
  obtain ⟨_,_,_,y,Q,_,_,_,grad,rad,_⟩ := flag
  let v := x-p
  have q : quad Q v = 0 := ((Set.ext_iff.mp rad v).mp ha).2 v same
  have gv : gradientAt F v = 0 := funext fun i ↦ (grad _ same i).trans (by rw [q,zero_mul]; rfl)
  have eq := cubicGradient_add hom p v
  rw [show p+v=x by dsimp only [v]; abel,show gradientAt F x=0 from funext hx.2,
    show gradientAt F p=0 from funext hp.2,gv,zero_add,add_zero] at eq
  exact eq.symm

/-- If A has at least two more dimensions than the full vertex, some
first polar in directions of A has a Hessian of rank at least two. -/
theorem normalFlag_radical_rankTwo [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (A : Submodule k (Vec k n)) (active : n+2 ≤ effective F + finrank k A) :
    ∃ a ∈ A, 2 ≤ (hessian F a).rank := by
  have size : finrank k (cubicHessianMap F).ker + 2 ≤ finrank k A := by
    rw [cubicHessianMap_ker hom]
    let V := (Fintype.linearCombination k fun i ↦ pderiv i F).ker
    change finrank k V + 2 ≤ finrank k A
    have : effective F + finrank k V = n := (vertex_kernel_rank F).2
    omega
  obtain ⟨a,ha,minor⟩ := symmetricFamily_nonzeroMinor_of_dimension (cubicHessianMap F)
    (fun x ↦ (cubicHessianMap_apply hom x) ▸ hessian_isSymm F x) A size
  rw [cubicHessianMap_apply hom] at minor
  exact ⟨a,ha,Nat.le_of_not_gt (fun h ↦ minor (twoRowMinorsZero_of_rank (by omega)))⟩

omit [NeZero (2:k)] in
theorem linearKernel_constructible {m : ℕ} (D : Vec k n →ₗ[k] Vec k m) :
    ∃ b, complexity (D.ker : Set (Vec k n)) b := by
  let P (i : Fin m) := linearPullback D (X i)
  let V : Chart k n := ⟨List.ofFn P,[]⟩
  obtain ⟨b,h⟩ := V.exists_bound
  have val (x : Vec k n) (i : Fin m) : eval x (P i) = D x i := (eval_linearPullback ..).trans (eval_X ..)
  have eq : (D.ker : Set _) = V.carrier := by
    ext x
    simp only [V,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_ofFn_iff,List.not_mem_nil,
      false_implies,implies_true,and_true,val,SetLike.mem_coe,LinearMap.mem_ker]
    exact ⟨fun z i ↦ congrFun z i,fun z ↦ funext z⟩
  exact ⟨_,eq ▸ Chart.complexity_carrier h⟩

omit [NeZero (2:k)] in
private theorem normalProjection_criticalDimension [Infinite k] (L : Vec k n →ₗ[k] Vec k 3)
    (onto : Function.Surjective L) (D : Vec k n →ₗ[k] Vec k n) (ann : L.ker ≤ D.ker)
    (rank : 2 ≤ finrank k (LinearMap.range D)) : dimAtMost (L '' (D.ker : Set _)) 1 := by
  obtain ⟨J,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let P := D.comp J
  have factor (x : Vec k n) : P (L x) = D x := by
    apply sub_eq_zero.mp
    change D (J (L x)) - D x = 0
    rw [← map_sub]
    exact ann (show L (J (L x)-x) = 0 by rw [map_sub,show L (J (L x)) = L x from DFunLike.congr_fun inv _,sub_self])
  have covers : LinearMap.range D ≤ LinearMap.range P := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,factor x⟩
  have lower := rank.trans (Submodule.finrank_mono covers)
  have rk := P.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at rk
  apply dimAtMost_subset (T := (P.ker : Set _))
  · rintro _ ⟨x,hx,rfl⟩
    exact (factor x).trans hx
  · exact Or.inr ⟨_,subspace_affineDim P.ker,by exact_mod_cast (show finrank k P.ker ≤ 1 by omega)⟩

private theorem regularSingularFibre [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) {a : Vec k n} (ha : a ∈ A)
    (T : Set (Vec k n)) (inside : T ⊆ singularCone F \ (H : Set _))
    (regular : ∀ x ∈ T, hessian F a *ᵥ x ≠ 0)
    (L : Vec k n →ₗ[k] Vec k 3) (ker : L.ker=S) (w : Vec k 3) :
    dimAtMost {x ∈ T | L x=w} (finrank k A - 1 : ℕ) := by
  let W := {x ∈ T | L x=w}
  rcases W.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · exact Or.inl empty
  let U := A ⊓ (hessian F p).mulVecLin.ker
  have out : a ∉ U := fun h ↦ regular p hp.1 ((cubicHessian_mul_swap hom a p).trans h.2)
  have strict : U < A := lt_of_le_of_ne inf_le_left (fun eq ↦ out (eq ▸ ha))
  have less := Submodule.finrank_lt_finrank_of_lt strict
  have diff (x) (hx : x ∈ W) : x-p ∈ U := by
    obtain ⟨sp,op⟩ := inside hp.1
    apply normalFlag_singularDifference_hessian hom flag sp (inside hx.1).1 op
    rw [← ker,LinearMap.mem_ker,map_sub,hx.2,hp.2,sub_self]
  have dim := fibreDimension_of_sub_mem U W (fun x hx z hz ↦ by
    rw [show x-z=(x-p)-(z-p) by abel]
    exact U.sub_mem (diff x hx) (diff z hz))
  apply dimAtMost_of_affineDim_le
  exact (affineDim_le_of_dimAtMost dim).trans (by exact_mod_cast (show finrank k U ≤ finrank k A-1 by omega))

/-- Every maximal component lies in H even at R=3 and s=8, with an
arbitrary original vertex. The same argument covers s=9 and above. -/
theorem normalFlag_maximalComponents_rankThree [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 3) (essential : 8 ≤ effective F)
    (span : finrank k S+3=n) {d : ℕ} (ambient : d+4=n) (dim : affineDim (singularCone F)=d) :
    ∀ Z, maxSingularComponent F Z → Z ⊆ (H : Set _) := by
  obtain ⟨y,_,_,_,hyper,_,_,rank⟩ := flag.2.2.2
  have qu := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at qu
  let b := finBasisOfFinrankEq k (Vec k n ⧸ S) (show finrank k (Vec k n ⧸ S) = 3 by omega)
  let L := b.equivFun.toLinearMap.comp S.mkQ
  have ker : L.ker=S := by
    ext x
    change b.equivFun (S.mkQ x) = 0 ↔ x ∈ S
    rw [b.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero S
  have onto : Function.Surjective L := b.equivFun.surjective.comp S.mkQ_surjective
  obtain ⟨a,ha,rankD⟩ := normalFlag_radical_rankTwo hom A (by omega)
  let D := (hessian F a).mulVecLin
  let T := singularCone F \ (H : Set _)
  let W := T ∩ (D.ker : Set _)
  let U := T ∩ (D.ker : Set _)ᶜ
  obtain ⟨ct,ht⟩ := normalFlag_singularOff_constructible hom flag
  obtain ⟨cd,hd⟩ := linearKernel_constructible D
  obtain ⟨cc,hc⟩ := constructibleComplement_bound n cd
  have ann : L.ker ≤ D.ker := ker ▸ normalFlag_radicalHessian hom flag ha
  have baseW := normalProjection_criticalDimension L onto D ann
    ((Matrix.finrank_range_mulVecLin (hessian F a)).symm ▸ rankD)
  have boundedW := linearProjection_fibre_dimension W ⟨_,ht.inter hd⟩ L (e := finrank k A) (fun w ↦ by
    apply fibreDimension_of_sub_mem
    rintro x ⟨hx,ax⟩ z ⟨hz,az⟩
    apply normalFlag_singularDifference hom flag hz.1.1 hx.1.1 hz.1.2
    rw [← ker,LinearMap.mem_ker,map_sub,ax,az,sub_self])
  have imageW := (affineDim_mono (Set.image_mono (show W ⊆ (D.ker : Set _) from Set.inter_subset_right))).trans
    (affineDim_le_of_dimAtMost (d:=1) baseW)
  obtain ⟨P,_,nz,van⟩ := normalFlag_projectedSingular_quadric hom flag (by omega) L ker onto
  have imageU := (affineDim_mono ((Set.image_mono (show U ⊆ singularCone F from fun _ h ↦ h.1.1)).trans van)).trans
    (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=2) nz))
  have boundedU := linearProjection_fibre_dimension U ⟨_,ht.inter (hc k _ hd)⟩ L
    (regularSingularFibre hom flag ha U Set.inter_subset_left (fun _ h ↦ h.2) L ker)
  have capW := boundedW.trans (add_le_add_left imageW _)
  have capU := boundedU.trans (add_le_add_left imageU _)
  have lower : 0 < finrank k A := by
    have := (vertex_kernel_rank F).2
    omega
  have cover : T ⊆ W ∪ U := fun p hp ↦ by
    by_cases h : p ∈ D.ker
    · exact Or.inl ⟨hp,h⟩
    · exact Or.inr ⟨hp,h⟩
  apply maximalSingularComponent_subset_of_offDimension hyper dim (by omega : 1+finrank k A < d)
  apply (affineDim_mono cover).trans
  apply affineDim_le_of_dimAtMost (d:=1+finrank k A)
  apply dimAtMost_union (dimAtMost_of_affineDim_le W (by exact_mod_cast capW))
  apply dimAtMost_of_affineDim_le
  exact capU.trans (by exact_mod_cast (show 2+(finrank k A-1) ≤ 1+finrank k A by omega))

end DimensionGrowth
