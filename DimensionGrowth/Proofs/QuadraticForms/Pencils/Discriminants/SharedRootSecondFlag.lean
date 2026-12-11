/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootSingularPair
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairNormalFlags
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootBinaryCoordinates

/-! A second transverse flag for the actual common-root coordinates
of the cubic. The same coordinates exhibit the decomposable tensor
of the first derivatives on the intermediate plane. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- The two kernels of the normalized binary coordinates: on the
intermediate plane ker(w|H), the original singular plane is ker(z). -/
theorem binaryCoordinatePlane_kernel {k : Type} [Field k] {n : ℕ} (H S : Submodule k (Vec k n))
    (sh : S≤H) (L : Vec k n →ₗ[k] Vec k 2) (kernel : ∀ x : H, L x.val=0 ↔ x.val∈S) :
    let w := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).comp L
    let z := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 0).comp L
    (H ⊓ w.ker) ⊓ z.ker=S := by
  intro w z
  ext x
  constructor
  · rintro ⟨⟨xh,wx⟩,zx⟩
    exact (kernel ⟨x,xh⟩).mp (funext (fun i ↦ by fin_cases i; exact zx; exact wx))
  · intro xs
    have eq := (kernel ⟨x,sh xs⟩).mpr xs
    exact ⟨⟨sh xs,congrFun eq 1⟩,congrFun eq 0⟩

/-- Polarization on T turns the first-polar factorization into the
split Hessian tensor used for the Plücker heights of the two factors. -/
theorem splitPolar_hessian_of_values {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (T H : Submodule k (Vec k n)) (w z m : Vec k n →ₗ[k] k)
    (values : ∀ x∈T, ∀ d∈H, eval x (polar F d)=w d*(z x*m x)) :
    ∀ d∈H, ∀ x∈T, ∀ y∈T, x ⬝ᵥ hessian F d *ᵥ y=w d*(z x*m y+z y*m x) := by
  intro d hd x hx y hy
  have diagonal (v : Vec k n) (hv : v∈T) : v ⬝ᵥ hessian F d *ᵥ v=2*(w d*(z v*m v)) := by
    rw [←values v hv d hd,←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom d)).2.2 v
  have sum := diagonal (x+y) (T.add_mem hx hy)
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    (hessian_isSymm F d).dotProduct_mulVec_comm (x:=y) (y:=x),diagonal x hx,diagonal y hy,map_add,map_add] at sum
  linear_combination sum/2

/-- If F vanishes on the intermediate plane T in the common-root
pencil, the second plane is the kernel of a linear form on T whose
restriction to S is the coefficient of zw. For every tangent
direction of H the polar on T factors with these same two planes. -/
theorem sharedRootCoordinates_secondFlag {k : Type} [Field k] [CharZero k] {n R : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (L V : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective (L.comp H.subtype))
    (out : Function.Surjective (V.comp S.subtype)) (kernel : ∀ x : H, L x.val=0 ↔ x.val∈S)
    (formula : ∀ (s : S) (x : H), eval x.val (polar F s.val)=V s.val 0*L x.val 0*L x.val 1+V s.val 1*(L x.val 1)^2)
    (vanish : ∀ x : H, L x.val 1=0 → eval x.val F=0) :
    let w := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).comp L
    let T := H ⊓ w.ker
    ∃ (m : Vec k n →ₗ[k] k) (S' A' : Submodule k (Vec k n)) (R' : ℕ),
      S'=T ⊓ m.ker ∧ (∀ s : S, m s.val=V s.val 0) ∧
      (∀ x∈T, ∀ d∈H, eval x (polar F d)=L d 1*(L x 0*m x)) ∧
      S≠S' ∧ finrank k S'=finrank k S ∧ S ⊔ S'=T ∧
      ((S : Set (Vec k n)) ∪ (S' : Set _)={x | x∈H ∧ ∀ d∈H, eval x (polar F d)=0}) ∧
      normalFlag F A' S' H R' := by
  intro w T
  let z := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 0).comp L
  let u := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 0).comp (V.comp S.subtype)
  let v := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).comp (V.comp S.subtype)
  have kerZ : T ⊓ z.ker=S := binaryCoordinatePlane_kernel H S flag.2.1 L kernel
  obtain ⟨p,pcoord⟩ := onto ![0,1]
  obtain ⟨t,tcoord⟩ := onto ![1,0]
  obtain ⟨a,acoord⟩ := out ![1,0]
  obtain ⟨b,bcoord⟩ := out ![0,1]
  have tp : t.val∈T := ⟨t.property,congrFun tcoord 1⟩
  have wp : w p.val=1 := congrFun pcoord 1
  have gu (x : Vec k n) (hx : x∈T) := vanish ⟨x,hx.1⟩ hx.2
  obtain ⟨m,restrict,fac,ne,dim,total,intrinsic⟩ :=
    sharedRoot_singularPair hom flag w z rfl kerZ p.val t.val p.property wp tp (congrFun tcoord 0)
      u v ⟨b,congrFun bcoord 0,(congrFun bcoord 1).trans_ne one_ne_zero⟩
      ⟨a,(congrFun acoord 0).trans_ne one_ne_zero⟩ (fun s x hx ↦ formula s ⟨x,hx⟩) gu
  let S' := T ⊓ m.ker
  have le : S'≤H := inf_le_left.trans (inf_le_left : T≤H)
  have sing (x : Vec k n) (hx : x∈S') := ((Set.ext_iff.mp intrinsic x).mp (Or.inr hx)).2
  obtain ⟨A',R',second⟩ := normalFlag_of_sectionSingularPlane hom flag S' le sing
  refine ⟨m,S',A',R',rfl,restrict,?_,ne,dim,total,intrinsic,second⟩
  intro x hx d hd
  rw [hyperplanePolar_on_vanishingPlane w (T:=T) rfl p.val p.property wp gu hx hd,fac x hx]
  rfl

end DimensionGrowth
