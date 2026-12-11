/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.SquarePolarFlagHeight
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The single-square tensor in original coordinates. Its normal row is
chosen on the descended kernel plane, so no constants from an auxiliary
field enter the ground-field bound. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

theorem relativeHyperplane_equation {k : Type} [Field k] {n : ℕ} {T H : Submodule k (Vec k n)}
    (sub : T≤H) (dim : finrank k T+1=finrank k H) :
    ∃ (p : Vec k n) (w : Vec k n →ₗ[k] k), p∈H ∧ w p=1 ∧ H ⊓ w.ker=T := by
  obtain ⟨p,ph,off⟩ := Set.not_subset.mp (show ¬(H : Set (Vec k n))⊆T from
    fun le ↦ (by have := Submodule.finrank_mono (show H≤T from le); omega))
  obtain ⟨w,kill,wp⟩ := LinearMap.exists_extend_of_notMem (0 : T →ₗ[k] k) off (1:k)
  have nz : w.comp H.subtype≠0 := fun eq ↦ one_ne_zero (wp.symm.trans (DFunLike.congr_fun eq (⟨p,ph⟩ : H)))
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [LinearMap.ker_comp,← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at d
  exact ⟨p,w,ph,wp,(Submodule.eq_of_le_of_finrank_eq (le_inf sub
    (fun x hx ↦ (show w x=0 from DFunLike.congr_fun kill (⟨x,hx⟩ : T)))) (by omega)).symm⟩

/-- Recover an original equation for the square and its output
functional from descended planes. The latter has precisely the
original cubic section vertex for its kernel inside S. -/
theorem squareOutput_originalFactors {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    {S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)} (sub : S≤baseSpace H)
    (f : Vec (Alg K) n →ₗ[Alg K] Alg K) (p : Vec (Alg K) n) (ph : p∈baseSpace H) (fp : f p=1)
    (square : ∀ s∈S, ∀ x∈baseSpace H, eval x (polar (geometric F) s)=(f x)^2*eval p (polar (geometric F) s))
    (Tdesc : baseSpace (planeFieldPoints K (baseSpace H ⊓ f.ker))=baseSpace H ⊓ f.ker)
    (vertex : baseSpace (sectionVertexSpace F H)≤S)
    (dim : finrank K (sectionVertexSpace F H)+1=finrank K (planeFieldPoints K S)) :
    ∃ u w : Vec K n →ₗ[K] K, (∃ s∈planeFieldPoints K S, u s≠0) ∧ (∃ x∈H, w x≠0) ∧
      planeFieldPoints K S ⊓ u.ker=sectionVertexSpace F H ∧ H ⊓ w.ker=planeFieldPoints K (baseSpace H ⊓ f.ker) ∧
      ∀ s∈planeFieldPoints K S, ∀ x∈H, eval x (polar F s)=u s*(w x)^2 := by
  let T := planeFieldPoints K (baseSpace H ⊓ f.ker)
  let ι := algebraMap K (Alg K)
  let lift := extendVec (n:=n) ι
  have lifted {x : Vec K n} (hx : x∈H) : lift x∈baseSpace H := Submodule.subset_span ⟨x,hx,rfl⟩
  have original {x : Vec K n} (hx : lift x∈baseSpace H) : x∈H :=
    (show planeFieldPoints K (baseSpace H)=H from planeFieldPoints_extension H) ▸
      (show x∈planeFieldPoints K (baseSpace H) from hx)
  have nz : f.comp (baseSpace H).subtype≠0 := fun e ↦ one_ne_zero (fp.symm.trans (DFunLike.congr_fun e (⟨p,ph⟩ : baseSpace H)))
  have dt := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [LinearMap.ker_comp,← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,← Tdesc,
    baseSpace_finrank,baseSpace_finrank] at dt
  obtain ⟨b,w,bh,wb,kernelW⟩ := relativeHyperplane_equation (show T≤H from fun _ hx ↦ original hx.1) dt
  have fw (x : Vec K n) (hx : x∈H) : f (lift x)=ι (w x)*f (lift b) := by
    let y := x-w x • b
    have inside : y∈T := kernelW ▸ (show y∈H ⊓ w.ker from ⟨H.sub_mem hx (H.smul_mem _ bh),by simp [y,wb]⟩)
    have zero : f (lift y)=0 := inside.2
    have ext : lift y=lift x-ι (w x) • lift b := by
      funext j
      simp only [lift,y,extendVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul]
    rwa [ext,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at zero
  let u := dotProductEquiv K (Fin n) (gradientAt F b)
  have ub (s : Vec K n) : u s=eval b (polar F s) := by
    rw [eval_polar_eq_dot_gradient]
    exact dotProduct_comm (gradientAt F b) s
  have formula (s : Vec K n) (hs : s∈planeFieldPoints K S) (x : Vec K n) (hx : x∈H) :
      eval x (polar F s)=u s*(w x)^2 := by
    apply ι.injective
    rw [ub,map_mul,map_pow,evalPolar_extension,evalPolar_extension]
    change eval (lift x) (polar (geometric F) (lift s))=eval (lift b) (polar (geometric F) (lift s))*(ι (w x))^2
    rw [square (lift s) hs (lift x) (lifted hx),square (lift s) hs (lift b) (lifted bh),fw x hx]
    ring
  have kerU : planeFieldPoints K S ⊓ u.ker=sectionVertexSpace F H := by
    ext x
    constructor
    · rintro ⟨hx,ux⟩
      exact ⟨original (sub hx),fun z hz ↦ (formula x hx z hz).trans (by rw [show u x=0 from ux,zero_mul])⟩
    · intro hx
      exact ⟨vertex (Submodule.subset_span ⟨x,hx,rfl⟩),(ub x).trans (hx.2 b bh)⟩
  have nu : ∃ s∈planeFieldPoints K S, u s≠0 := by
    by_contra! all
    have sub : planeFieldPoints K S≤u.ker := fun s hs ↦ all s hs
    rw [inf_eq_left.mpr sub] at kerU
    rw [kerU] at dim
    omega
  exact ⟨u,w,nu,⟨b,bh,wb.trans_ne one_ne_zero⟩,kerU,kernelW,formula⟩

/-- The height inequality for the original section vertex of a cubic
with a single nonzero square. Both kernel and span are taken at their
actual ground-field points; the factorization may be geometric. -/
theorem squareOutput_originalVertexHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (A S : Submodule (Alg K) (Vec (Alg K) n))
      (H : Submodule K (Vec K n)) (r : ℕ) (f : Vec (Alg K) n →ₗ[Alg K] Alg K) (p : Vec (Alg K) n),
      F.IsHomogeneous 3 → singularCodim F 3 → normalFlag (geometric F) A S (baseSpace H) r →
      finrank (Alg K) S+2=finrank (Alg K) (baseSpace H) → p∈baseSpace H → f p=1 →
      (∀ s∈S, ∀ x∈baseSpace H, eval x (polar (geometric F) s)=(f x)^2*eval p (polar (geometric F) s)) →
      (∃ s∈S, eval p (polar (geometric F) s)≠0) →
      planeHeight (sectionVertexSpace F H)*planeHeight (planeFieldPoints K (baseSpace H ⊓ f.ker))^2 ≤
        C*coeffHeight F*planeHeight (planeFieldPoints K S)*planeHeight H^2 := by
  obtain ⟨C,hC,height⟩ := squarePolarFlag_height K n 3 1
  refine ⟨C,hC,?_⟩
  intro F A S H r f p hom cod flag width ph fp square active
  have singular := squareOutput_reducedSingularSpan hom cod flag width f p ph fp square active
  obtain ⟨desc,_⟩ := intrinsicNormalFlag_descends hom flag singular
  have Tdesc := squareOutput_kernelPlane_descends desc f p square active
  obtain ⟨vertex,dim⟩ := squareOutput_originalVertex hom singular f p ph square active
  have ds : finrank K (planeFieldPoints K S)=finrank (Alg K) S := by rw [←baseSpace_finrank,desc]
  obtain ⟨u,w,nu,nw,eu,tw,formula⟩ := squareOutput_originalFactors flag.2.1 f p ph fp square Tdesc vertex (dim.trans ds.symm)
  have dh := flag.2.2.1
  rw [baseSpace_finrank] at width dh
  have bound := height F (planeFieldPoints K S) H u w hom
    (by have := coordinateAnnihilator_rank (planeFieldPoints K S); omega)
    (by have := coordinateAnnihilator_rank H; omega) nu nw formula
  rwa [eu,tw] at bound

end DimensionGrowth
