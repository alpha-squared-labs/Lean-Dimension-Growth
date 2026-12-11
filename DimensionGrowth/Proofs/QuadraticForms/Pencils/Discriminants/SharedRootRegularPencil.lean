/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootGroundPencil
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankWitnessDescent
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilCommonRadical
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalHessianKernel
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.RestrictedHessianRankExtension

/-! At full transverse rank, the ground pencil above the conjugate
hyperplanes has an invertible member. A maximal-rank kernel would
otherwise be isotropic for the rank-two member and lie in both spans. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Full rank follows from an anisotropic direction on the kernel
of a corank-one member, even over a finite ground field. -/
theorem Pencil.sevenRegular_of_kernel {k : Type} [Field k] (P : Pencil k 7)
    (size : (7 : Cardinal)≤Cardinal.mk k) (six : 6≤P.M₀.rank)
    (active : ∀ v : Vec k 7,P.M₀ *ᵥ v=0 → quad P.M₁ v=0 → v=0) : P.regular := by
  classical
  let ι := algebraMap k (Alg k)
  by_contra no
  have small (s : Vec k 2) : (P.matrix s).rank<7 := by
    by_contra! high
    have eq := (P.matrix s).rank_le_card_width.antisymm (by simpa using high)
    exact no ⟨s,((mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr eq)).map detMonoidHom).ne_zero⟩
  have cap (t : Alg k) : (P.M₀.map ι+t • P.M₁.map ι).rank≤6 := by
    by_contra! high
    obtain ⟨s,hs⟩ := P.rankWitness_of_extension 7 size ![1,t] (by simpa using (show 7≤(P.M₀.map ι+t • P.M₁.map ι).rank by omega))
    exact (small s).not_ge hs
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor _ _).mp six
  have six' : 6≤(P.M₀.map ι).rank := (flagFrame_rank_iff_minor _ _).mpr ⟨a,b,by
    change (ι.mapMatrix (P.M₀.submatrix a b)).det≠0
    rwa [←ι.map_det,map_ne_zero]⟩
  have m : P.matrix ![1,0]=P.M₀ := by simp [Pencil.matrix]
  have rank := small ![1,0]
  rw [m] at rank
  have dim := P.M₀.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dim
  obtain ⟨v,kill,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (show 1≤finrank k P.M₀.mulVecLin.ker by omega))
  change P.M₀ *ᵥ v=0 at kill
  let v' := extendVec ι v
  have mapped (M : Mat k 7) : ι ∘ (M *ᵥ v) = M.map ι *ᵥ v' := funext (ι.map_mulVec M v)
  have kg : P.M₀.map ι *ᵥ v'=0 := by rw [←mapped,kill]; ext i; exact ι.map_zero
  have zero := symmetricPencil_kernelPair (P.M₀.map ι) (P.M₁.map ι) (P.sym₀.map ι)
    (fun t ↦ (cap t).trans six') kg kg
  apply nv (active v kill _)
  apply ι.injective
  change ι (v ⬝ᵥ P.M₁ *ᵥ v)=ι 0
  rwa [ι.map_dotProduct,mapped,ι.map_zero]

/-- Kernel vectors of the framed quadratic polar pair trivially
with the whole tangent range for the ground Hessian. -/
theorem quadraticPolarFrame_kernel {k : Type} [Field k] [NeZero (2:k)] {m n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (L : Vec k m →ₗ[k] Vec k n) (p : Vec k n)
    (M : Mat k m) (sym : M.IsSymm) (diag : ∀ x,quad M x=eval (L x) (polar F p))
    {v : Vec k m} (kill : M *ᵥ v=0) : hessian F p *ᵥ L v∈coordinateAnnihilator L.range := by
  apply (mem_coordinateAnnihilator _ _).mpr
  rintro _ ⟨x,rfl⟩
  have value (z : Vec k m) : L z ⬝ᵥ hessian F p *ᵥ L z=2*(z ⬝ᵥ M *ᵥ z) := by
    have h := (quadricHessian_spec (cubicPolar_homogeneous hom p)).2.2 (L z)
    change L z ⬝ᵥ cubicHessianMap F p *ᵥ L z=_ at h
    rwa [cubicHessianMap_apply hom,←diag] at h
  have eq := value (x+v)
  rw [map_add,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    (hessian_isSymm F p).dotProduct_mulVec_comm (x:=L v) (y:=L x),value,value,
    mulVec_add,kill,add_zero,add_dotProduct,sym.dotProduct_mulVec_comm (x:=v) (y:=x),kill,dotProduct_zero] at eq
  simp only [dotProduct_zero] at eq
  rw [dotProduct_comm]
  apply (mul_eq_zero.mp (show 2*(L x ⬝ᵥ hessian F p *ᵥ L v)=0 by linear_combination eq)).resolve_left (NeZero.ne (2:k))

private theorem framedPolar_kernel_mem {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {m n R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k n)}
    {A S : Submodule (Alg k) (Vec (Alg k) n)} (flag : normalFlag (geometric F) A S (baseSpace H) R)
    (L : Vec k m →ₗ[k] Vec k n) (inside : S≤baseSpace L.range) (p : Vec k n) (off : p∉H)
    (M : Mat k m) (sym : M.IsSymm) (diag : ∀ x,quad M x=eval (L x) (polar F p))
    {x : Vec k m} (kill : M *ᵥ x=0) (inSpan : extendVec (algebraMap k (Alg k)) (L x)∈S) :
    extendVec (algebraMap k (Alg k)) (L x)∈A := by
  let ι := algebraMap k (Alg k)
  have out : extendVec ι p∉baseSpace H := fun hx ↦ off
    ((show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) ▸ (show p∈planeFieldPoints k (baseSpace H) from hx))
  have transverse := offCentre_restrictedRadical (hom.map _) flag out
  change restrictedMatrixRadical (hessian (geometric F) (extendVec ι p)) S=A at transverse
  have ann := quadraticPolarFrame_kernel hom L p M sym diag kill
  have lifted : extendVec ι (hessian F p *ᵥ L x)∈baseSpace (coordinateAnnihilator L.range) :=
    Submodule.subset_span ⟨_,ann,rfl⟩
  rw [baseSpace_coordinateAnnihilator] at lifted
  have mv : extendVec ι (hessian F p *ᵥ L x) = hessian (geometric F) (extendVec ι p) *ᵥ extendVec ι (L x) := by
    rw [show hessian (geometric F) (extendVec ι p)=(hessian F p).map ι from Matrix.ext (hessianSamples_map ι F p)]
    exact funext (ι.map_mulVec _ _)
  rw [←transverse,mem_restrictedMatrixRadical]
  exact ⟨inSpan,fun w hw ↦ (dotProduct_comm ..).trans (mv ▸ (mem_coordinateAnnihilator _ _).mp lifted w (inside hw))⟩

/-- The ground pencil's common radical maps into the original geometric
radical. Its dimension is bounded by the corank on the marked span. -/
theorem sharedRootPencil_commonRadical_finrank_le {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {m n R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k n)}
    {A S : Submodule (Alg k) (Vec (Alg k) n)} (flag : normalFlag (geometric F) A S (baseSpace H) R)
    (L : Vec k m →ₗ[k] Vec k n) (inj : Function.Injective L) (inside : S≤baseSpace L.range)
    (p : Vec k n) (off : p∉H) (P : Pencil k m)
    (diag : ∀ x,quad P.M₀ x=eval (L x) (polar F p))
    (isotropic : ∀ x,quad P.M₁ x=0 → extendVec (algebraMap k (Alg k)) (L x)∈S) :
    finrank k P.commonRadical+R≤finrank (Alg k) S := by
  have inclusion : baseSpace (P.commonRadical.map L)≤A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,image,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp image
    have member (t : Vec k 2) : P.matrix t *ᵥ x=0 :=
      (iInf_le (fun u : Vec k 2 ↦ (P.matrix u).mulVecLin.ker) t) hx
    have first : P.M₀ *ᵥ x=0 := by simpa [Pencil.matrix] using member ![1,0]
    have second : P.M₁ *ᵥ x=0 := by simpa [Pencil.matrix] using member ![0,1]
    apply framedPolar_kernel_mem hom flag L inside p off P.M₀ P.sym₀ diag first
    apply isotropic x
    change x ⬝ᵥ (P.M₁ *ᵥ x)=0
    rw [second,dotProduct_zero]
  have dim := Submodule.finrank_mono inclusion
  rw [baseSpace_finrank,←(Submodule.equivMapOfInjective L inj P.commonRadical).finrank_eq] at dim
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dims⟩ := flag
  omega

/-- A vector on both conjugate spans cannot annihilate the ground
polar at an off-hyperplane point when its transverse radical vanishes. -/
theorem sharedRootPencil_sevenRegular {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k 9)}
    {A S : Submodule (Alg k) (Vec (Alg k) 9)} (flag : normalFlag (geometric F) A S (baseSpace H) 6)
    (width : finrank (Alg k) S+3=9) (size : (7 : Cardinal)≤Cardinal.mk k)
    (L : Vec k 7 →ₗ[k] Vec k 9) (inj : Function.Injective L) (inside : S≤baseSpace L.range)
    (p : Vec k 9) (off : p∉H) (P : Pencil k 7) (six : 6≤P.M₀.rank)
    (diag : ∀ x,quad P.M₀ x=eval (L x) (polar F p))
    (isotropic : ∀ x,quad P.M₁ x=0 → extendVec (algebraMap k (Alg k)) (L x)∈S) : P.regular := by
  apply P.sevenRegular_of_kernel size six
  intro x kill iso
  have rad := framedPolar_kernel_mem hom flag L inside p off P.M₀ P.sym₀ diag kill (isotropic x iso)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dims⟩ := flag
  have bot : A=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [bot,Submodule.mem_bot] at rad
  apply inj
  rw [map_zero]
  ext j
  apply (algebraMap k (Alg k)).injective
  exact (congrFun rad j).trans (map_zero (algebraMap k (Alg k))).symm

end DimensionGrowth
