/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointCommonConjugateCore
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputRationalFlag
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputFlagPolars
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! Derivatives along a descended intersection of two six-planes are
five independent ternary quadrics on the quotient by their span. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Ground-field directions and actual ground-field quadratic polars. The
common zero set of all five derivatives has codimension at least two in
the original ten geometric coordinates. -/
theorem sixQuaternary_corePolars_of_invariance {k : Type} [Field k] [NeZero (2:Alg k)] (E : Endpoint k 10 6 4)
    (indep : LinearIndependent (Alg k) E.H) (I D : Submodule k (Vec k 10)) (ri : finrank k I=5)
    (rd : finrank k D=7) (free : baseSpace I≤geometricEndpointFreePlane E)
    (invariant : ∀ a∈baseSpace I,∀ d∈baseSpace D,∀ x,
      endpointFreeSlope E (x+d) a=endpointFreeSlope E x a) :
    ∃ (π : Vec k 10 →ₗ[k] Vec k 3) (u : Fin 5 → Vec k 10) (M : NormalForms k 3 5),
      Function.Surjective π ∧ π.ker=D ∧ Submodule.span k (Set.range u)=I ∧
      (∀ i,polar E.F (u i)=linearPullback π (M.outputs i)) ∧ M.geometricModel.base.Subsingleton ∧
      codimAtLeast {x : Vec (Alg k) 10 | ∀ i,eval x (geometric (polar E.F (u i)))=0} 2 := by
  classical
  let K := Alg k
  let η := algebraMap k K
  obtain ⟨e,R,over,ker⟩ := endpointRationalBlock_frames (s:=3) D rd (by decide)
  let π := (LinearMap.snd k (Vec k 7) (Vec k 3)).comp e.toLinearMap
  let P := (LinearMap.snd K (Vec K 7) (Vec K 3)).comp R.toLinearMap
  let T := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k 7) (Vec k 3))
  let S := R.symm.toLinearMap.comp (LinearMap.inr K (Vec K 7) (Vec K 3))
  have projExt (x) : P (extendVec η x)=extendVec η (π x) := congrArg Prod.snd (over x)
  have tailExt (x) : S (extendVec η x)=extendVec η (T x) := by
    apply R.injective
    change R (R.symm (0,extendVec η x))=R (extendVec η (e.symm (0,x)))
    rw [R.apply_symm_apply,over,e.apply_symm_apply]
    change (0,extendVec η x)=(extendVec η (0:Vec k 7),extendVec η x)
    rw [show extendVec η (0:Vec k 7)=0 from funext fun _ ↦ map_zero η]
  have sectionK (x) : π (T x)=x := congrArg Prod.snd (e.apply_symm_apply (0,x))
  have sectionG (x) : P (S x)=x := congrArg Prod.snd (R.apply_symm_apply (0,x))
  have ksub : π.ker=D := by
    ext x
    have geom : extendVec η x∈baseSpace D ↔ x∈D := by
      change x∈planeFieldPoints k (baseSpace D) ↔ _
      have eq : planeFieldPoints k (baseSpace D)=D := planeFieldPoints_extension (L:=Alg k) D
      rw [eq]
    rw [←geom,←ker]
    change π x=0 ↔ P (extendVec η x)=0
    rw [projExt]
    constructor
    · rintro zero; rw [zero];exact funext fun _ ↦ map_zero η
    exact fun zero ↦ funext fun j ↦ (map_eq_zero η).mp (congrFun zero j)
  let B := finBasisOfFinrankEq k I ri
  let u (i : Fin 5) : Vec k 10 := B i
  let g (i : Fin 5) := extendVec η (u i)
  have uInd : LinearIndependent k u := B.linearIndependent.map' I.subtype I.ker_subtype
  have gInd : LinearIndependent K g := (linearIndependent_algebraMap_comp_iff (S:=K) (v:=u)).mpr uInd
  have inCore (i) : g i∈baseSpace I := Submodule.subset_span ⟨u i,(B i).property,rfl⟩
  have inFree (i) := free (inCore i)
  let Q (i) := linearPullback T (polar E.F (u i))
  have hom := IsHomogeneous.of_map η.injective (endpoint_geometricHomogeneous E)
  have qhom (i) : (Q i).IsHomogeneous 2 := homogeneous_linearPullback _ (cubicPolar_homogeneous hom _)
  have slope (w : Vec K 10) (i) : endpointFreeSlope E w (g i)=eval (P w) (geometric (Q i)) := by
    have space : w-S (P w)∈baseSpace D := (ker _).mp (show P (w-S (P w))=0 by rw [map_sub,sectionG,sub_self])
    have val := invariant _ (inCore i) _ space (S (P w))
    rw [show S (P w)+(w-S (P w))=w by abel] at val
    rw [val,show Q i=_ from rfl,geometricPullback_value T S tailExt,extendPolar]
    exact (endpointFreeSlope_polar E (g i) (inFree i) (S (P w))).symm
  have qInd : LinearIndependent k Q := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel i
    let w := ∑ j,η (c j) • g j
    have uw : w∈geometricEndpointFreePlane E := Submodule.sum_mem _ fun j _ ↦ (geometricEndpointFreePlane E).smul_mem _ (inFree j)
    have vanish (x) : endpointFreeSlope E x w=0 := by
      change endpointFreeSlope E x (∑ j,η (c j) • g j)=0
      simp only [map_sum,map_smul,smul_eq_mul,slope]
      have z := congrArg (fun A : Poly k 3 ↦ eval (P x) (geometric A)) rel
      simpa only [geometric,map_sum,smul_eq_C_mul,map_mul,MvPolynomial.map_C,eval_C,map_zero] using z
    have zero := endpointFreeSlopes_separate E indep w uw vanish
    exact (map_eq_zero η).mp (Fintype.linearIndependent_iff.mp gInd (fun j ↦ η (c j)) zero i)
  let M : NormalForms k 3 5 := ⟨Q,qhom,qInd,0,isHomogeneous_zero ..⟩
  have val (x) (i) : eval x (geometric (polar E.F (u i)))=eval (P x) (geometric (Q i)) := by
    rw [extendPolar];exact (endpointFreeSlope_polar E _ (inFree i) _).trans (slope x i)
  have cut (i) : polar E.F (u i)=linearPullback π (M.outputs i) := by
    apply MvPolynomial.map_injective η η.injective
    apply MvPolynomial.funext
    intro x
    exact (val x i).trans (geometricPullback_value π P projExt (M.outputs i) x).symm
  have small := fiveTernary_base_subsingleton M.geometricModel (by decide)
  obtain ⟨v,line⟩ := normalForms_radialBase_of_subsingleton M.geometricModel small
  let W := (K ∙ v).comap P
  have dker : finrank K P.ker=7 := endpointFramePlane_finrank R
  have rk := quotientComap_finrank P (fun x ↦ ⟨S x,sectionG x⟩) (K ∙ v)
  have one : finrank K (K ∙ v)≤1 := by
    by_cases zero : v=0
    · rw [zero,Submodule.span_zero_singleton,finrank_bot];decide
    exact (finrank_span_singleton zero).le
  have dim : finrank K W≤8 := by change finrank K (K ∙ v)+finrank K P.ker=finrank K W at rk;omega
  have sub : {x : Vec K 10 | ∀ i,eval x (geometric (polar E.F (u i)))=0}⊆(W:Set _) :=
    fun x hx ↦ line _ (fun i ↦ (val x i).symm.trans (hx i))
  refine ⟨π,u,M,fun x ↦ ⟨T x,sectionK x⟩,ksub,subspaceBasis_span B,cut,small,Or.inr ⟨by decide,?_⟩⟩
  exact (affineDim_mono sub).trans ((subspace_affineDim W).trans_le (by exact_mod_cast dim))

/-- Ground-field directions and actual ground-field quadratic polars. The
common zero set of all five derivatives has codimension at least two in
the original ten geometric coordinates. -/
theorem sixQuaternary_corePolars {k : Type} [Field k] [NeZero (2:Alg k)] (E : Endpoint k 10 6 4)
    (indep : LinearIndependent (Alg k) E.H) (I D : Submodule k (Vec k 10)) (ri : finrank k I=5)
    (rd : finrank k D=7) (core : baseSpace I≤endpointGaloisCore E) (hull : baseSpace D≤endpointGaloisHull E) :
    ∃ (π : Vec k 10 →ₗ[k] Vec k 3) (u : Fin 5 → Vec k 10) (M : NormalForms k 3 5),
      Function.Surjective π ∧ π.ker=D ∧ Submodule.span k (Set.range u)=I ∧
      (∀ i,polar E.F (u i)=linearPullback π (M.outputs i)) ∧ M.geometricModel.base.Subsingleton ∧
      codimAtLeast {x : Vec (Alg k) 10 | ∀ i,eval x (geometric (polar E.F (u i)))=0} 2 := by
  apply sixQuaternary_corePolars_of_invariance E indep I D ri rd
    (fun _ h ↦ endpointGaloisCore_free E (core h))
  exact fun a ha d hd ↦ endpointCoreSlope_invariant E (NeZero.ne _) a (core ha) d (hull hd)

/-- The common derivative open is an actual endpoint mask: it is
Galois-invariant in the original variables, depends only on the four
normal coordinates, and removes every zero of the six outputs. -/
theorem sixQuaternary_polarEndpointMask {k : Type} [Field k] (E : Endpoint k 10 6 4)
    (u : Fin 5 → Vec k 10) (free : ∀ i,extendVec (algebraMap k (Alg k)) (u i)∈geometricEndpointFreePlane E) :
    ∃ A : Endpoint k 10 6 4,A.F=E.F ∧ A.frame=E.frame ∧ A.H=E.H ∧ A.G=E.G ∧
      A.openSet={x | ∃ i,eval x (geometric (polar E.F (u i)))≠0} ∧ complexity A.openSet 10 ∧
      ∀ z∈A.normalOpen,(fun j ↦ eval z (E.H j))≠0 := by
  let K := Alg k
  let g (i) := extendVec (algebraMap k K) (u i)
  let Q (i) := geometric (polar E.F (u i))
  let O := {x : Vec K 10 | ∃ i,eval x (Q i)≠0}
  let N := {z : Vec K 4 | ∃ i,dot (fun j ↦ eval z (E.H j)) (E.frame (g i)).1≠0}
  have val (x) (i) : eval x (Q i)=dot (fun j ↦ eval (E.frame x).2 (E.H j)) (E.frame (g i)).1 := by
    change eval x (geometric (polar E.F (u i)))=_
    rw [extendPolar,endpointFreeSlope_polar E _ (free i)]
    rfl
  have agree (x) : x∈O ↔ (E.frame x).2∈N := by
    change (∃ i,eval x (Q i)≠0) ↔ _
    simp only [val];rfl
  have fixed (σ : K ≃ₐ[k] K) (x) : extendVec σ.toRingHom x∈O ↔ x∈O := by
    change (∃ i,eval (extendVec σ.toRingHom x) (geometric (polar E.F (u i)))≠0) ↔
      ∃ i,eval x (geometric (polar E.F (u i)))≠0
    apply exists_congr
    intro i
    rw [geometricAut_eval σ (polar E.F (u i)) x]
    exact map_ne_zero σ
  let A : Endpoint k 10 6 4 := ⟨E.F,O,N,E.frame,E.H,E.quad,E.G,E.cubic,agree,fixed,E.eqn⟩
  refine ⟨A,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · let C (i : Fin 5) : Chart K 10 := ⟨[],[Q i]⟩
    have hom := IsHomogeneous.of_map (algebraMap k K).injective (endpoint_geometricHomogeneous E)
    have deg (i) : (Q i).totalDegree≤10 := ((cubicPolar_homogeneous hom (u i)).map _).totalDegree_le.trans (by decide)
    refine ⟨by decide,List.ofFn C,by simp,?_,?_⟩
    · intro H hh
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
      simpa [C,Chart.bounded] using deg i
    ext x
    change (∃ i,eval x (Q i)≠0) ↔ ∃ H∈List.ofFn C,x∈H.carrier
    have memC (i) : x∈(C i).carrier ↔ eval x (Q i)≠0 := by
      change ((∀ p∈([] : List (Poly K 10)),eval x p=0) ∧ ∀ p∈[Q i],eval x p≠0) ↔ _
      simp
    constructor
    · rintro ⟨i,nz⟩
      exact ⟨C i,List.mem_ofFn.mpr ⟨i,rfl⟩,(memC i).mpr nz⟩
    rintro ⟨H,hh,mem⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact ⟨i,(memC i).mp mem⟩
  · rintro z ⟨i,nz⟩ zero
    exact nz (by rw [zero];exact zero_dotProduct _)

/-- On an arbitrary original coordinate grid, deleting both endpoints
of the five-ternary polar mask costs at most twice the codimension-two
grid bound, uniformly in the shift. This works over finite fields as well. -/
theorem fiveTernary_twoEndpointDeletedGrid {k α : Type} [Field k] {n : ℕ}
    (M : NormalForms k 3 5) (π : Vec k n →ₗ[k] Vec k 3) (onto : Function.Surjective π)
    (T : Finset α) (red : α → Vec k n) (inj : Set.InjOn red T) {L : ℝ} (hL : 1≤L)
    (grid : ∀ i,((T.image (fun x ↦ red x i)).card:ℝ)≤L) (h : Vec k n) :
    ((T.filter (fun x ↦ M.mapValue (π (red x))=0 ∨ M.mapValue (π (red x+h))=0)).card:ℝ)≤2*L^(n-2) := by
  classical
  obtain ⟨v,line⟩ := normalForms_radialBase_of_subsingleton M (fiveTernary_base_subsingleton M (by decide))
  let W := (k ∙ v).comap π
  have rank := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have add := quotientComap_finrank π onto (k ∙ v)
  have one : finrank k (k ∙ v)≤1 := by
    by_cases zero : v=0
    · rw [zero,Submodule.span_zero_singleton,finrank_bot];decide
    exact (finrank_span_singleton zero).le
  have dim : finrank k W≤n-2 := by change finrank k (k ∙ v)+finrank k π.ker=finrank k W at add;omega
  have oneEnd (d : Vec k n) : ((T.filter (fun x ↦ M.mapValue (π (red x+d))=0)).card:ℝ)≤L^(n-2) := by
    let T' := T.filter (fun x ↦ M.mapValue (π (red x+d))=0)
    let z (a) := red a+d
    have into (x) (hx : x∈T') : z x∈W := line _ (fun i ↦ congrFun (Finset.mem_filter.mp hx).2 i)
    have injects : Set.InjOn z T' := fun x hx y hy eq ↦ inj (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hy).1 (add_right_cancel (show red x+d=red y+d from eq))
    have width (i) : ((T'.image (fun x ↦ z x i)).card:ℝ)≤L := by
      let A := T.image (fun x ↦ red x i)
      have sub : T'.image (fun x ↦ z x i)⊆A.image (·+d i) := by
        intro a ha
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_image.mpr ⟨red x i,Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,rfl⟩,rfl⟩
      exact (Nat.cast_le.mpr ((Finset.card_le_card sub).trans Finset.card_image_le)).trans (grid i)
    exact (linearGrid_card W T' z injects into hL width).trans (pow_le_pow_right₀ hL dim)
  have first : ((T.filter (fun x ↦ M.mapValue (π (red x))=0)).card:ℝ)≤L^(n-2) := by simpa using oneEnd 0
  rw [Finset.filter_or]
  exact (Nat.cast_le.mpr (Finset.card_union_le ..)).trans (by push_cast;linarith [oneEnd h])

end DimensionGrowth
