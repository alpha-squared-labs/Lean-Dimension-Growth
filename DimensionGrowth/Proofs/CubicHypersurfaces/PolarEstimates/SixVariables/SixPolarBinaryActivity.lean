/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlanePair
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineSingularPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneIntersectionHeight
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The gradient of the actual cubic on the descended seven-space.
Its nonzero binary pencil follows from the dimension of the singular
locus of the original generically finite endpoint. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- On the sum of two singular linear spaces of a cubic the entire
ambient gradient is invariant under translation by their intersection. -/
theorem cubicGradient_twoPlaneCore [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (U V : Submodule k (Vec k n)) (uSing : ∀ u∈U,gradientAt F u=0) (vSing : ∀ v∈V,gradientAt F v=0)
    (x : Vec k n) (hx : x∈U⊔V) (z : Vec k n) (hz : z∈U⊓V) :
    gradientAt F (z+x)=gradientAt F x := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  have null := cubicGradient_add hom z v
  rw [vSing _ (V.add_mem hz.2 hv),vSing z hz.2,vSing v hv,zero_add,add_zero] at null
  rw [←add_assoc,cubicGradient_add hom (z+u) v,cubicGradient_add hom u v,
    uSing _ (U.add_mem hz.1 hu),uSing _ hu,←cubicHessianMap_apply hom,map_add,add_mulVec,
    cubicHessianMap_apply hom,cubicHessianMap_apply hom,←null,zero_add]

private theorem binarySection_axes {K : Type} [Field K] (U V : Submodule K (Vec K n))
    (B : Vec K 2 →ₗ[K] Vec K n) (cover : (U⊓V)⊔B.range=U⊔V) (uv : ¬U≤V) (vu : ¬V≤U) :
    ∃ T : Vec K 2 ≃ₗ[K] Vec K 2,∀ j,B (T (Pi.single j 1))∈U ∨ B (T (Pi.single j 1))∈V := by
  have pick (P Q : Submodule K (Vec K n)) (full : (P⊓Q)⊔B.range=P⊔Q) (outside : ¬P≤Q) :
      ∃ y,B y∈P ∧ B y∉Q := by
    obtain ⟨a,ha,out⟩ := Set.not_subset.mp outside
    have mem : a∈(P⊓Q)⊔B.range := full ▸ (show P≤P⊔Q from le_sup_left) ha
    obtain ⟨i,hi,_,⟨y,rfl⟩,eq⟩ := Submodule.mem_sup.mp mem
    refine ⟨y,?_,fun hy ↦ out (eq ▸ Q.add_mem hi.2 hy)⟩
    exact (P.add_mem_iff_right hi.1).mp (eq ▸ ha)
  obtain ⟨u,hu,nu⟩ := pick U V cover uv
  obtain ⟨v,hv,nv⟩ := pick V U (by simpa only [inf_comm V U,sup_comm V U] using cover) vu
  let L : Vec K 2 →ₗ[K] Vec K 2 :=
    (LinearMap.proj (R:=K) (φ:=fun _ : Fin 2 ↦ K) 0).smulRight u+
      (LinearMap.proj (R:=K) (φ:=fun _ : Fin 2 ↦ K) 1).smulRight v
  have val (x : Vec K 2) : L x=x 0 • u+x 1 • v := rfl
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have z := congrArg B hx
    rw [val,map_add,map_smul,map_smul,map_zero] at z
    have a : x 0=0 := by
      by_contra bad
      apply nu
      apply (V.smul_mem_iff bad).mp
      rw [eq_neg_of_add_eq_zero_left z];exact V.neg_mem (V.smul_mem _ hv)
    have b : x 1=0 := by
      by_contra bad
      apply nv
      apply (U.smul_mem_iff bad).mp
      rw [a,zero_smul,zero_add] at z
      rw [z];exact U.zero_mem
    exact funext fun i ↦ by fin_cases i <;> assumption
  let T := LinearEquiv.ofBijective L ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨T,fun j ↦ ?_⟩
  change B (L (Pi.single j 1))∈U ∨ _
  fin_cases j
  · left;simpa [val,Pi.single_apply] using hu
  · right;change B (L (Pi.single 1 1))∈V;simpa [val,Pi.single_apply] using hv

/-- For every ground-field complement of the descended five-space in the
seven-space, the ten original partials form a nonzero pencil of nonsingular
binary quadrics. The two geometric planes may be supplied before reduction. -/
theorem sixQuaternary_gradientBinaryPencil [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (U V : Submodule (Alg k) (Vec (Alg k) 10))
    (singU : (U:Set _)⊆singularCone (geometric E.F)) (singV : (V:Set _)⊆singularCone (geometric E.F))
    (uv : ¬U≤V) (vu : ¬V≤U) (spanZero : ∀ y∈U⊔V,eval y (geometric E.F)=0)
    (I D W : Submodule k (Vec k 10)) (core : baseSpace I=U⊓V) (hull : baseSpace D=U⊔V)
    (dim : finrank k D=7) (sum : I⊔W=D) (b : Basis (Fin 2) k W) :
    ∃ (A : Mat k 2) (c : Vec k 10),A.IsSymm ∧ IsUnit A ∧ c≠0 ∧
      ∀ (i : Fin 10) (w : Vec k 2),eval (frameEmbedding b w) (pderiv i E.F)=c i*quad A w := by
  let K := Alg k
  let φ := algebraMap k K
  let B := frameEmbedding b
  let S := (B.toMatrix'.map φ).mulVecLin
  let Q (i : Fin 10) := linearPullback B (pderiv i E.F)
  have eqn : (endpointNormalForms E indep).hasModel (geometric E.F) := ⟨E.frame.toLinearMap,E.frame.surjective,E.eqn⟩
  have dimension : affineDim (singularCone (geometric E.F))=(6:ℕ) := by
    rcases (endpointNormalForms E indep).base.finite_or_infinite with fin|inf
    · exact ((endpointNormalForms E indep).finiteBase_singularPlanes eqn gen fin (by decide)).1
    exact (sixQuaternary_infiniteBase_singularPlanes (endpointNormalForms E indep) eqn inf).1
  have cover : (U⊓V)⊔S.range=U⊔V := by
    change (U⊓V)⊔(B.toMatrix'.map φ).mulVecLin.range=U⊔V
    rw [(frameEmbedding_baseChange b).2,←core,←hull,←sum]
    exact (planeFieldExtension_sup (L:=Alg k) I W).symm
  have quietU (x) (hx : x∈U) : gradientAt (geometric E.F) x=0 := funext (singU hx).2
  have quietV (x) (hx : x∈V) : gradientAt (geometric E.F) x=0 := funext (singV hx).2
  have mapQ (i) (w) : eval w (geometric (Q i))=gradientAt (geometric E.F) (S w) i := by
    change eval w (geometric (linearPullback B (pderiv i E.F)))=eval (S w) (pderiv i (geometric E.F))
    simp only [geometric,linearPullback_baseChange,eval_linearPullback,pderiv_map];rfl
  obtain ⟨T,axes⟩ := binarySection_axes U V S cover uv vu
  have active : ∃ i,Q i≠0 := by
    by_contra! zero
    have full : (baseSpace D:Set _)⊆singularCone (geometric E.F) := by
      intro y hy
      have hD := hull ▸ hy
      refine ⟨spanZero y hD,?_⟩
      obtain ⟨z,hz,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (cover.symm ▸ hD)
      have inside : S w∈U⊔V := cover ▸ (show S.range≤(U⊓V)⊔S.range from le_sup_right) (LinearMap.mem_range_self S w)
      intro i
      change gradientAt (geometric E.F) (z+S w) i=0
      rw [cubicGradient_twoPlaneCore (endpoint_geometricHomogeneous E) U V quietU quietV _ inside _ hz,←mapQ,zero i]
      simp [geometric]
    have bound := affineDim_mono full
    rw [subspace_affineDim,baseSpace_finrank,dim,dimension] at bound
    norm_num at bound
  have root (i j) : eval (T (Pi.single j 1)) (geometric (Q i))=0 := by
    rw [mapQ]
    rcases axes j with h|h
    · exact congrFun (quietU _ h) i
    exact congrFun (quietV _ h) i
  have ground : E.F.IsHomogeneous 3 := IsHomogeneous.of_map φ.injective (endpoint_geometricHomogeneous E)
  have two : (2:k)≠0 := fun z ↦ (NeZero.ne (2:K)) (by simpa only [map_ofNat,map_zero] using congrArg φ z)
  obtain ⟨A,c,sym,unit,nz,form⟩ := sixPolarBinary_commonAxisPencil Q
    (fun i ↦ homogeneous_linearPullback _ (show (pderiv i E.F).IsHomogeneous 2 from ground.pderiv)) T root active two
  exact ⟨A,c,sym,unit,nz,fun i w ↦ (eval_linearPullback B w _).symm.trans (form i w)⟩

/-- Apply the pencil theorem to the actual moving endpoint. The original
three-dimensional quotient and its five independent quadrics are kept. -/
theorem sixQuaternary_movingBinaryPencil [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E indep).genericallyFinite)
    (moved : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    ∃ (I D W : Submodule k (Vec k 10)) (u : Fin 5 → Vec k 10)
      (π : Vec k 10 →ₗ[k] Vec k 3) (H : NormalForms k 3 5) (b : Basis (Fin 2) k W)
      (A : Mat k 2) (c : Vec k 10),
      I⊔W=D ∧ Function.Surjective π ∧ π.ker=D ∧ Submodule.span k (Set.range u)=I ∧
      (∀ i,polar E.F (u i)=linearPullback π (H.outputs i)) ∧
      (∀ y∈baseSpace D,eval y (geometric E.F)=0) ∧
      baseSpace I≤geometricEndpointFreePlane E ∧
      A.IsSymm ∧ IsUnit A ∧ c≠0 ∧
      ∀ (i : Fin 10) (w : Vec k 2),eval (frameEmbedding b w) (pderiv i E.F)=c i*quad A w := by
  let K := Alg k
  let U := geometricEndpointFreePlane E
  obtain ⟨σ,I,D,π,u,H,dif,core,hull,ri,rd,onto,ker,span,pol,_,_⟩ := sixQuaternary_movingPolars E indep gen moved
  let V := geometricPlaneAction 10 σ U
  have rk : finrank K V=finrank K U := geometricPlaneAction_finrank σ U
  have uv : ¬U≤V := fun h ↦ dif (Submodule.eq_of_le_of_finrank_eq h rk.symm)
  have vu : ¬V≤U := fun h ↦ dif (Submodule.eq_of_le_of_finrank_eq h rk).symm
  have inside : I≤D := by
    rw [←planeFieldPoints_extension (L:=Alg k) I,←planeFieldPoints_extension (L:=Alg k) D]
    change planeFieldPoints k (baseSpace I)≤planeFieldPoints k (baseSpace D)
    rw [core,hull];exact fun _ hi ↦ (show U≤U⊔V from le_sup_left) hi.1
  obtain ⟨W,disj,sum⟩ := IsModularLattice.exists_disjoint_and_sup_eq inside
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq I W
  rw [sum,disj.eq_bot,finrank_bot,add_zero,ri,rd] at ranks
  let b := finBasisOfFinrankEq k W (show finrank k W=2 by omega)
  have law := endpointSumOfFreePlanes E U V (geometricEndpointFreePlane_laws E)
    (endpointPlaneLaws_conjugate E U (geometricEndpointFreePlane_laws E) σ) (NeZero.ne _)
  have uSing : (U:Set _)⊆singularCone (geometric E.F) := fun x hx ↦
    (endpointNormalForms E indep).singular_of_normalZero E.frame.toLinearMap E.eqn x hx
  have vSing : (V:Set _)⊆singularCone (geometric E.F) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,h⟩ := uSing hx
    refine ⟨(geometricAut_eval σ E.F x).trans ((congrArg σ z).trans σ.map_zero),fun i ↦ ?_⟩
    have der : pderiv i (geometric E.F)=geometric (pderiv i E.F) := pderiv_map ..
    change eval (extendVec σ.toRingHom x) (pderiv i (geometric E.F))=0
    rw [der,geometricAut_eval,←der,h,map_zero]
  obtain ⟨A,c,sy,unit,nz,form⟩ := sixQuaternary_gradientBinaryPencil E indep gen U V uSing vSing uv vu law.1 I D W core hull rd sum b
  exact ⟨I,D,W,u,π,H,b,A,c,sum,onto,ker,span,pol,hull ▸ law.1,core ▸ inf_le_left,sy,unit,nz,form⟩

end DimensionGrowth
