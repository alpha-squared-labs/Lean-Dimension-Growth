/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGroundSpace
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilPolarWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples

/-! The preimage of the pencil's common radical is intrinsic in the
original cubic and its tangent space. In particular the radical also
descends when the geometric matrices of the pencil are unavailable
over the ground field. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

@[expose] def pencilTangentRadical (F : Poly k n) (S : Submodule k (Vec k n)) : Submodule k (Vec k n) :=
  S ⊓ ⨅ s : S, (hessian F s.val).mulVecLin.ker

theorem mem_pencilTangentRadical (F : Poly k n) (S : Submodule k (Vec k n)) (a : Vec k n) :
    a∈pencilTangentRadical F S ↔ a∈S ∧ ∀ s∈S, hessian F s *ᵥ a=0 := by
  simp only [pencilTangentRadical,Submodule.mem_inf,Submodule.mem_iInf,Subtype.forall]
  rfl

namespace Pencil

/-- Mixed third polars recover the common matrix radical in the
original coordinates, for any number of additional vertex directions. -/
theorem tangentRadical_preimage [CharZero k] (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (onto : Function.Surjective R)
    (values : ∀ v, eval v F=quad (P.matrix (R v).2) (R v).1 +
      dot (fun i ↦ eval (R v).2 (P.b i)) (R v).1 + eval (R v).2 P.C) :
    pencilTangentRadical F ((LinearMap.snd k (Vec k m) (Vec k 2)).comp R).ker =
      (P.commonRadical.prod ⊥).comap R := by
  let S := ((LinearMap.snd k (Vec k m) (Vec k 2)).comp R).ker
  have pair (x z s : Vec k n) (hx : x∈S) (hs : s∈S) :
      z ⬝ᵥ hessian F s *ᵥ x=2*((R s).1 ⬝ᵥ P.matrix (R z).2 *ᵥ (R x).1) :=
    (cubicHessian_triple_swap hom ..).trans
      ((cubicMixedPolar_hessian hom z s x).symm.trans (P.model_mixedPolar hom R values z s x hs hx))
  ext x
  rw [mem_pencilTangentRadical]
  change (x∈S ∧ ∀ s∈S, hessian F s *ᵥ x=0) ↔ (R x).1∈P.commonRadical ∧ (R x).2=0
  constructor
  · rintro ⟨hx,all⟩
    refine ⟨?_,hx⟩
    simp only [commonRadical,Submodule.mem_iInf]
    intro t
    change P.matrix t *ᵥ (R x).1=0
    obtain ⟨z,hz⟩ := onto (0,t)
    funext i
    obtain ⟨s,hs⟩ := onto (Pi.single i 1,0)
    have inside : s∈S := congrArg Prod.snd hs
    have eq := pair x z s hx inside
    rw [all _ inside,dotProduct_zero,hz,hs,single_one_dotProduct] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (by norm_num)
  · rintro ⟨rad,hx⟩
    refine ⟨hx,?_⟩
    have all : ∀ t : Vec k 2, (R x).1∈(P.matrix t).mulVecLin.ker := by
      simpa only [commonRadical,Submodule.mem_iInf] using rad
    intro s hs
    funext i
    let z : Vec k n := Pi.single i 1
    have eq := pair x z s hx hs
    rw [show P.matrix (R z).2 *ᵥ (R x).1=0 from all _,dotProduct_zero,mul_zero] at eq
    exact (single_one_dotProduct ..).symm.trans eq

/-- The rank of the pulled-back radical adds exactly the true
vertex dimension. -/
theorem tangentRadical_dimension [CharZero k] (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (onto : Function.Surjective R)
    (values : ∀ v, eval v F=quad (P.matrix (R v).2) (R v).1 +
      dot (fun i ↦ eval (R v).2 (P.b i)) (R v).1 + eval (R v).2 P.C) :
    let S := ((LinearMap.snd k (Vec k m) (Vec k 2)).comp R).ker
    finrank k (pencilTangentRadical F S) = finrank k P.commonRadical + finrank k R.ker := by
  let A := (P.commonRadical.prod (⊥ : Submodule k (Vec k 2))).comap R
  let L := (LinearMap.fst k (Vec k m) (Vec k 2)).comp (R.comp A.subtype)
  have range : L.range=P.commonRadical := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property.1
    intro x hx
    obtain ⟨v,hv⟩ := onto (x,0)
    exact ⟨⟨v,(show R v∈P.commonRadical.prod ⊥ by rw [hv]; exact ⟨hx,rfl⟩)⟩,congrArg Prod.fst hv⟩
  have kernel : L.ker.map A.subtype=R.ker := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact Prod.ext hv v.property.2
    · intro hx
      have zero : R x=0 := hx
      have mem : x∈A := (show R x∈P.commonRadical.prod ⊥ from zero ▸ Submodule.zero_mem _)
      exact ⟨⟨x,mem⟩,congrArg Prod.fst zero,rfl⟩
  have dims := L.finrank_range_add_finrank_ker
  rw [range,←Submodule.finrank_map_subtype_eq A L.ker,kernel] at dims
  dsimp only
  rw [P.tangentRadical_preimage hom R onto values]
  exact dims.symm

end Pencil

/-- Conjugating a Hessian and its vector recovers every equation
defining the descended radical, even though the pencil was geometric. -/
theorem pencilTangentRadical_descends [CharZero k] (F : Poly k n) (S : Submodule k (Vec k n)) :
    let A := pencilTangentRadical (geometric F) (baseSpace S)
    baseSpace (planeFieldPoints k A)=A := by
  let V := baseSpace S
  let G := geometric F
  let A := pencilTangentRadical G V
  apply baseSpace_of_galoisStable
  intro σ
  have forward (τ : Alg k ≃ₐ[k] Alg k) (a : Vec (Alg k) n) (ha : a∈A) : extendVec τ.toRingHom a∈A := by
    have stable : extendVec (n:=n) τ.toRingHom '' (V : Set _ )=(V : Set _) :=
      congrArg SetLike.coe (geometricPlaneAction_baseSpace τ S)
    have fixed : map τ.toRingHom G=G := by
      change map τ.toRingHom (map (algebraMap k (Alg k)) F)=map (algebraMap k (Alg k)) F
      rw [MvPolynomial.map_map]
      exact congrArg (fun h : k →+* Alg k ↦ map h F) (RingHom.ext τ.commutes)
    obtain ⟨av,rad⟩ := (mem_pencilTangentRadical G V a).mp ha
    refine (mem_pencilTangentRadical G V _).mpr ⟨stable.le (Set.mem_image_of_mem _ av),?_⟩
    intro s hs
    obtain ⟨y,hy,rfl⟩ := stable.ge hs
    have equiv : hessian G (extendVec τ.toRingHom y)=(hessian G y).map τ.toRingHom := by
      ext i j
      change hessian G (τ.toRingHom ∘ y) i j=τ.toRingHom (hessian G y i j)
      simpa only [fixed] using hessianSamples_map τ.toRingHom G y i j
    rw [equiv]
    funext i
    exact (τ.toRingHom.map_mulVec (hessian G y) a i).symm.trans ((congrArg τ (congrFun (rad y hy) i)).trans τ.map_zero)
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact forward σ x hx
  · intro x hx
    exact ⟨extendVec σ.symm.toRingHom x,forward σ.symm x hx,funext (fun i ↦ σ.apply_symm_apply (x i))⟩

end DimensionGrowth
