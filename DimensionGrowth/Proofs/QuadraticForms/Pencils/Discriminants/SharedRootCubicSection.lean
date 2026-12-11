/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootTensorFlag
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A nonzero cubic on the common-root intermediate plane is a cube;
its zero space is the whole singular locus of the section in H. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

omit [CharZero k] in
private theorem selfPolar {F : Poly k n} (hom : F.IsHomogeneous 3) (x : Vec k n) :
    eval x (polar F x)=3*eval x F := by
  rw [eval_polar_eq_dot_gradient]
  simpa only [dot,gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
    using congrArg (eval x) hom.sum_X_mul_pderiv

omit [CharZero k] in
/-- On T the common zeros of the polar outputs from S consist of the
whole plane; there are no other common zeros on H. -/
theorem sharedRootTensor_commonZeros_of_odd [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {E S T H : Submodule k (Vec k n)} (flag : sharedRootTensorFlag F E S T H) :
    (T : Set (Vec k n))={x | x∈H ∧ ∀ s∈S, eval x (polar F s)=0} := by
  obtain ⟨_,_,th,_,L,u,_,out,_,kt,_,tensor⟩ := flag
  have diag (s : S) (x : H) : 2*eval x.val (polar F s.val)=
      2*u s 0*L x 0*L x 1+u s 1*(L x 1)^2 := by
    have p : x.val ⬝ᵥ hessian F s.val *ᵥ x.val=2*eval x.val (polar F s.val) := by
      rw [←cubicHessianMap_apply hom]
      exact (quadricHessian_spec (cubicPolar_homogeneous hom s.val)).2.2 _
    refine (p.symm.trans (tensor s x x)).trans ?_
    simp [binarySymmetricEntries,sharedRootMatrix,mulVec,dotProduct,Fin.sum_univ_two]
    ring
  ext x
  constructor
  · intro hx
    let x' : H := ⟨x,th hx⟩
    refine ⟨x'.property,fun s hs ↦ ?_⟩
    have eq := diag ⟨s,hs⟩ x'
    rw [(kt x').mpr hx] at eq
    exact (mul_eq_zero.mp (eq.trans (by ring))).resolve_left (NeZero.ne (2:k))
  · rintro ⟨xh,van⟩
    let x' : H := ⟨x,xh⟩
    obtain ⟨s,hs⟩ := out ![0,1]
    have eq := diag s x'
    rw [van s.val s.property,hs] at eq
    exact (kt x').mp ((pow_eq_zero_iff (by decide : 2≠0)).mp (by simpa using eq.symm))

theorem sharedRootTensor_commonZeros {F : Poly k n} (hom : F.IsHomogeneous 3)
    {E S T H : Submodule k (Vec k n)} (flag : sharedRootTensorFlag F E S T H) :
    (T : Set (Vec k n))={x | x∈H ∧ ∀ s∈S, eval x (polar F s)=0} :=
  sharedRootTensor_commonZeros_of_odd hom flag

omit [CharZero k] in
theorem sharedRootTensor_dimensions {F : Poly k n} {E S T H : Submodule k (Vec k n)}
    (flag : sharedRootTensorFlag F E S T H) : S≤T ∧ finrank k S+1=finrank k T ∧ finrank k T+1=finrank k H := by
  obtain ⟨_,sh,th,_,L,u,out,_,ks,kt,_⟩ := flag
  let w := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).comp L
  obtain ⟨p,hp⟩ := out ![0,1]
  have nz : w≠0 := fun z ↦ one_ne_zero ((congrFun hp 1).symm.trans (DFunLike.congr_fun z p))
  have kT : w.ker.map H.subtype=T := by
    ext x
    exact ⟨fun ⟨v,hv,h⟩ ↦ h ▸ (kt v).mp hv,fun hx ↦ ⟨⟨x,th hx⟩,(kt _).mpr hx,rfl⟩⟩
  have kS : L.ker.map H.subtype=S := by
    ext x
    exact ⟨fun ⟨v,hv,h⟩ ↦ h ▸ (ks v).mp hv,fun hx ↦ ⟨⟨x,sh hx⟩,(ks _).mpr hx,rfl⟩⟩
  have dt := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have ds := L.finrank_range_add_finrank_ker
  rw [←Submodule.finrank_map_subtype_eq,kT] at dt
  rw [LinearMap.range_eq_top.mpr out,finrank_top,finrank_fin_fun,←Submodule.finrank_map_subtype_eq,kS] at ds
  exact ⟨fun x hx ↦ (kt ⟨x,sh hx⟩).mp (congrFun ((ks _).mpr hx) 1),by omega,dt⟩

omit [CharZero k] in
/-- A cubic constant along S in the codimension-one quotient T/S is
a scalar cube there. The original tangential assumptions are just the
two mixed terms of the cubic addition formula. -/
theorem cubicRelativeCube_of_odd [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3) {S T : Submodule k (Vec k n)}
    (st : S≤T) (dim : finrank k S+1=finrank k T)
    (tangent : ∀ s∈S, ∀ d∈T, eval s (polar F d)=0)
    (mixed : ∀ d∈T, ∀ s∈S, eval d (polar F s)=0) (nz : ∃ x∈T, eval x F≠0) :
    ∃ (a : k) (z : Vec k n →ₗ[k] k), a≠0 ∧ T ⊓ z.ker=S ∧ (∃ t∈T, z t=1) ∧
      ∀ x∈T, eval x F=a*(z x)^3 := by
  obtain ⟨t,z,ht,zt,ker⟩ := relativeHyperplane_equation st dim
  have values (x : Vec k n) (hx : x∈T) : eval x F=eval t F*(z x)^3 := by
    let c := z x
    let s := x-c • t
    have ct := T.smul_mem c ht
    have zs : z s=0 := by simp [s,c,zt]
    have hs : s∈S := ker ▸ (show s∈T ⊓ z.ker from ⟨T.sub_mem hx ct,zs⟩)
    have root := (mul_eq_zero.mp ((selfPolar hom s).symm.trans (tangent s hs s (st hs)))).resolve_left (NeZero.ne (3:k))
    rw [←show s+c • t=x from sub_add_cancel ..,cubic_add_polars hom,root,hom.eval_smul,
      tangent s hs _ ct,mixed _ ct s hs,zero_add,add_zero,add_zero]
    change c^3*eval t F=eval t F*(z (s+c • t))^3
    rw [show s+c • t=x from sub_add_cancel ..,mul_comm]
  obtain ⟨v,hv,nv⟩ := nz
  exact ⟨eval t F,z,fun zero ↦ nv ((values v hv).trans (by rw [zero,zero_mul])),ker,⟨t,ht,zt⟩,values⟩

theorem cubicRelativeCube {F : Poly k n} (hom : F.IsHomogeneous 3) {S T : Submodule k (Vec k n)}
    (st : S≤T) (dim : finrank k S+1=finrank k T)
    (tangent : ∀ s∈S, ∀ d∈T, eval s (polar F d)=0)
    (mixed : ∀ d∈T, ∀ s∈S, eval d (polar F s)=0) (nz : ∃ x∈T, eval x F≠0) :
    ∃ (a : k) (z : Vec k n →ₗ[k] k), a≠0 ∧ T ⊓ z.ker=S ∧ (∃ t∈T, z t=1) ∧
      ∀ x∈T, eval x F=a*(z x)^3 :=
  cubicRelativeCube_of_odd hom st dim tangent mixed nz

omit [CharZero k] in
/-- A nonzero cube on the intermediate plane leaves a unique singular
space on H. This statement is geometric and allows an original vertex. -/
theorem sharedRootCube_intrinsicSpan_of_odd [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S T H : Submodule k (Vec k n)} {R : ℕ} (normal : normalFlag F A S H R)
    (flag : sharedRootTensorFlag F E S T H) (nz : ∃ x∈T, eval x F≠0) :
    (S : Set (Vec k n))={x | x∈H ∧ ∀ d∈H, eval x (polar F d)=0} := by
  have common := sharedRootTensor_commonZeros_of_odd hom flag
  obtain ⟨st,dim,_⟩ := sharedRootTensor_dimensions flag
  obtain ⟨a,z,na,ker,_,values⟩ := cubicRelativeCube_of_odd hom st dim
    (fun _ hs _ ht ↦ normalFlag_sectionTangents normal hs (flag.2.2.1 ht))
    (fun x hx ↦ ((Set.ext_iff.mp common x).mp hx).2) nz
  ext x
  constructor
  · exact fun hx ↦ ⟨normal.2.1 hx,fun d hd ↦ normalFlag_sectionTangents normal hx hd⟩
  · rintro ⟨xh,van⟩
    have xt : x∈T := (Set.ext_iff.mp common x).mpr ⟨xh,fun s hs ↦ van s (normal.2.1 hs)⟩
    have root := (mul_eq_zero.mp ((selfPolar hom x).symm.trans (van x xh))).resolve_left (NeZero.ne (3:k))
    have zero := (mul_eq_zero.mp ((values x xt).symm.trans root)).resolve_left na
    exact ker ▸ (show x∈T ⊓ z.ker from ⟨xt,(pow_eq_zero_iff (by decide : 3≠0)).mp zero⟩)

theorem sharedRootCube_intrinsicSpan {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S T H : Submodule k (Vec k n)} {R : ℕ} (normal : normalFlag F A S H R)
    (flag : sharedRootTensorFlag F E S T H) (nz : ∃ x∈T, eval x F≠0) :
    (S : Set (Vec k n))={x | x∈H ∧ ∀ d∈H, eval x (polar F d)=0} :=
  sharedRootCube_intrinsicSpan_of_odd hom normal flag nz

end DimensionGrowth
