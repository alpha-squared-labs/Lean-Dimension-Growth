/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineResidualConjugatePair
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingNormBlock
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingNormBlock
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryActivity
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingularPlanes

/-! The complementary binary block in the actual ground-field coordinates
of a moving single-line endpoint with nonzero residual on its base. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

/-- A ground-field binary block in an endpoint, with its quadratic and
linear terms on each translate, and invariance of the original mask. -/
structure EndpointBinaryNormBlock (E : Endpoint k n f t) where
  core : Submodule k (Vec k n)
  hull : Submodule k (Vec k n)
  block : Submodule k (Vec k n)
  basis : Basis (Fin 2) k block
  coreDim : finrank k core + 1 = f
  hullDim : finrank k hull = f+1
  disjoint : Disjoint core block
  join : core ⊔ block = hull
  singular : ∀ x ∈ hull, gradientAt E.F x = 0 ↔ x ∈ core
  matrix : Mat k 2
  symmetric : matrix.IsSymm
  unit : IsUnit matrix
  anisotropic : ∀ w, quad matrix w = 0 → w = 0
  coefficient : Vec k n
  active : coefficient ≠ 0
  phase : ∀ y w, eval (y + frameEmbedding basis w) E.F = eval y E.F +
    dot (frameEmbedding basis w) (gradientAt E.F y) + dot y coefficient * quad matrix w
  mask : ∀ w ∈ baseSpace block, ∀ x, x+w ∈ E.openSet ↔ x ∈ E.openSet

/-- Every translate has the same nonsplit quadratic norm, multiplied by
a fixed linear form on the original translation parameter. -/
theorem EndpointBinaryNormBlock.normCoordinates {E : Endpoint k n f t} (B : EndpointBinaryNormBlock E) :
    ∃ (δ : k) (e : Vec k 2 ≃ₗ[k] QuadraticAlgebra k δ 0) (c : Vec k n),
      ¬IsSquare δ ∧ c ≠ 0 ∧ ∀ y w, eval (y + frameEmbedding B.basis w) E.F =
        eval y E.F + dot (frameEmbedding B.basis w) (gradientAt E.F y) + dot y c * (e w).norm := by
  obtain ⟨δ,a,e,ns,na,read⟩ := binaryAnisotropic_normCoordinates B.matrix B.symmetric B.anisotropic
  refine ⟨δ,e,a • B.coefficient,ns,smul_ne_zero na B.active,fun y w ↦ ?_⟩
  rw [B.phase,read]
  change _ = _ + (y ⬝ᵥ (a • B.coefficient)) * _
  rw [dotProduct_smul,smul_eq_mul]
  change _ + (y ⬝ᵥ B.coefficient) * _ = _
  ring

theorem singleLine_nonzeroResidual_movingNormBlock [IsGalois k (Alg k)] [NeZero (2 : Alg k)]
    (E : Endpoint k n f 4) (li : LinearIndependent (Alg k) E.H)
    (line : singleLine (endpointNormalForms E li).base) (gen : (endpointNormalForms E li).genericallyFinite)
    (small : ∀ y ≠ 0, affineDim ((endpointNormalForms E li).fiber y) ≤ 1)
    (nonzero : ∃ p, (endpointNormalForms E li).mapValue p = 0 ∧ eval p E.G ≠ 0)
    (σ : Alg k ≃ₐ[k] Alg k)
    (moving : geometricPlaneAction n σ (geometricEndpointFreePlane E) ≠ geometricEndpointFreePlane E) :
    Nonempty (EndpointBinaryNormBlock E) := by
  let K := Alg k
  let φ := algebraMap k K
  let M := endpointNormalForms E li
  let U := geometricEndpointFreePlane E
  let V := geometricPlaneAction n σ U
  obtain ⟨_,I,D,core,hull,ri,rd⟩ := singleLine_nonzeroResidual_conjugateFlag E li line gen small nonzero σ moving
  have ru : finrank K U = f := endpointFramePlane_finrank E.frame
  have rv : finrank K V = f := (geometricPlaneAction_finrank σ U).trans ru
  have rI : finrank K ↥(U ⊓ V) + 1 = f := by rw [←core,baseSpace_finrank]; exact ri
  have quietU (x) (hx : x ∈ U) : gradientAt (geometric E.F) x = 0 :=
    funext (M.singular_of_normalZero E.frame.toLinearMap E.eqn x hx).2
  have quietV (x) (hx : x ∈ V) : gradientAt (geometric E.F) x = 0 :=
    funext (endpointConjugate_mem_singularCone E li σ x hx).2
  have hullIn : U ⊔ V ≤ endpointGaloisHull E :=
    sup_le (endpointGaloisHull_contains E) (le_iSup (fun τ ↦ geometricPlaneAction n τ U) σ)
  have flat (x) (hx : x ∈ U ⊔ V) :=
    singleLine_endpointGaloisHull_zero E (NeZero.ne _) li line x (hullIn hx)
  have dims : n = f+4 := by simpa only [finrank_prod,finrank_fin_fun] using E.frame.finrank_eq
  have present : M.hasModel (geometric E.F) := ⟨E.frame.toLinearMap,E.frame.surjective,E.eqn⟩
  have dim : affineDim (singularCone (geometric E.F)) = (f:ℕ) := by
    simpa only [dims,Nat.add_sub_cancel] using M.singleLine_singularDimension present line gen small
  have proper : ∃ x ∈ U ⊔ V, gradientAt (geometric E.F) x ≠ 0 := by
    by_contra! dead
    have all : (baseSpace D:Set _) ⊆ singularCone (geometric E.F) := fun x hx ↦
      ⟨flat x (hull ▸ hx),fun i ↦ congrFun (dead x (hull ▸ hx)) i⟩
    have d := affineDim_mono all
    rw [subspace_affineDim,baseSpace_finrank,rd,dim] at d
    exact (show ¬f+1 ≤ f by omega) (by exact_mod_cast d)
  have select := gradient_twoHyperplanes (endpoint_geometricHomogeneous E) U V (ru.trans rI.symm) (rv.trans rI.symm)
    quietU quietV proper
  have gr (x : Vec k n) (hx : x ∈ D) : gradientAt E.F x = 0 ↔ x ∈ I := by
    let y := extendVec φ x
    have into : y ∈ U ⊔ V := hull ▸ (Submodule.subset_span ⟨x,hx,rfl⟩ : y ∈ baseSpace D)
    have imm : extendVec σ.toRingHom y = y := funext fun i ↦ σ.commutes (x i)
    have both : y ∈ V ↔ y ∈ U := by
      constructor
      · rintro ⟨w,hw,eq⟩
        have same : w=y := funext fun i ↦ σ.injective ((congrFun eq i).trans (congrFun imm i).symm)
        exact same ▸ hw
      · intro h; exact ⟨y,h,imm⟩
    have geo : gradientAt (geometric E.F) y = extendVec φ (gradientAt E.F x) := by
      funext i
      change eval (φ ∘ x) (pderiv i (map φ E.F)) = φ (eval x (pderiv i E.F))
      rw [pderiv_map,map_eval]
    have gz : gradientAt E.F x = 0 ↔ gradientAt (geometric E.F) y = 0 := by
      rw [geo]
      exact ⟨fun zero ↦ by rw [zero]; exact funext fun _ ↦ φ.map_zero,
        fun zero ↦ funext fun i ↦ φ.injective ((congrFun zero i).trans φ.map_zero.symm)⟩
    rw [gz,select y into,←planeFieldPoints_extension (L:=K) I]
    change (y ∈ U ∨ y ∈ V) ↔ y ∈ baseSpace I
    rw [core]
    change (y ∈ U ∨ y ∈ V) ↔ y ∈ U ∧ y ∈ V
    simp [both]
  have inc : I ≤ D := by
    rw [←planeFieldPoints_extension (L:=K) I,←planeFieldPoints_extension (L:=K) D]
    change planeFieldPoints k (baseSpace I) ≤ planeFieldPoints k (baseSpace D)
    rw [core,hull]; exact fun x hx ↦ (show U ≤ U ⊔ V from le_sup_left) hx.1
  obtain ⟨W,disj,sum⟩ := IsModularLattice.exists_disjoint_and_sup_eq inc
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq I W
  rw [sum,disj.eq_bot,finrank_bot,add_zero,rd] at ranks
  let b := finBasisOfFinrankEq k W (show finrank k W = 2 by omega)
  let B := frameEmbedding b
  let S := (B.toMatrix'.map φ).mulVecLin
  let Q (i : Fin n) := linearPullback B (pderiv i E.F)
  have cover : (U ⊓ V) ⊔ S.range = U ⊔ V := by
    change (U ⊓ V) ⊔ (B.toMatrix'.map φ).mulVecLin.range = U ⊔ V
    rw [(frameEmbedding_baseChange b).2,←core,←hull,←sum]
    exact (planeFieldExtension_sup (L:=K) I W).symm
  have different : V ≠ U := moving
  obtain ⟨T,axes⟩ := binarySection_axes U V S cover
    (fun h ↦ different (Submodule.eq_of_le_of_finrank_eq h (ru.trans rv.symm)).symm)
    (fun h ↦ different (Submodule.eq_of_le_of_finrank_eq h (rv.trans ru.symm)))
  have root (i j) : eval (T (Pi.single j 1)) (geometric (Q i)) = 0 := by
    change eval _ (geometric (linearPullback B (pderiv i E.F))) = 0
    simp only [geometric,linearPullback_baseChange,eval_linearPullback,←pderiv_map]
    rcases axes j with h|h
    · exact congrFun (quietU _ h) i
    exact congrFun (quietV _ h) i
  have inW (w) : B w ∈ W := (b.equivFun.symm w).property
  have wD : W ≤ D := sum ▸ le_sup_right
  have noZero (w) (hw : gradientAt E.F (B w) = 0) : w = 0 := by
    have inI := (gr _ (wD (inW w))).mp hw
    apply frameEmbedding_injective b
    rw [map_zero]
    exact (Submodule.mem_bot k).mp (disj.eq_bot ▸ (show B w ∈ I ⊓ W from ⟨inI,inW w⟩))
  have active : ∃ i, Q i ≠ 0 := by
    by_contra! nil
    have zero : (Pi.single 0 (1:k) : Vec k 2) = 0 := noZero _ (funext fun i ↦ by
      change eval (B _) (pderiv i E.F) = 0
      rw [←eval_linearPullback,show linearPullback B (pderiv i E.F) = 0 from nil i,map_zero])
    simpa using congrFun zero 0
  have hom := IsHomogeneous.of_map φ.injective (endpoint_geometricHomogeneous E)
  have two : (2:k) ≠ 0 := fun z ↦ (NeZero.ne (2:K)) (by simpa only [map_ofNat,map_zero] using congrArg φ z)
  obtain ⟨A,c,sym,unit,nc,form⟩ := sixPolarBinary_commonAxisPencil Q
    (fun i ↦ homogeneous_linearPullback _ (show (pderiv i E.F).IsHomogeneous 2 from hom.pderiv)) T root active two
  have grad (w) : gradientAt E.F (B w) = quad A w • c := funext fun i ↦
    ((eval_linearPullback B w _).symm.trans (form i w)).trans (mul_comm ..)
  have vanish (w) : eval (B w) E.F = 0 := φ.injective <| (MvPolynomial.map_eval φ (B w) E.F).trans
    ((flat _ (hull ▸ (Submodule.subset_span ⟨B w,wD (inW w),rfl⟩ : extendVec φ (B w) ∈ baseSpace D))).trans φ.map_zero.symm)
  refine ⟨⟨I,D,W,b,ri,rd,disj,sum,gr,A,sym,unit,fun w hz ↦ noZero w (by rw [grad,hz,zero_smul]),c,nc,?_,?_⟩⟩
  · intro y w
    change eval (y+B w) E.F = _
    rw [cubicMixedAddition hom,vanish,eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,grad]
    change _ + 0 + (_ ⬝ᵥ _) + (_ ⬝ᵥ _) = _
    rw [dotProduct_smul,smul_eq_mul]
    simp only [dot,dotProduct]
    ring
  · intro w hw x
    apply endpointGaloisHull_mask E w _ x
    have incl : baseSpace W ≤ baseSpace D := Submodule.span_mono (Set.image_mono wD)
    exact hullIn (hull ▸ incl hw)

end DimensionGrowth
