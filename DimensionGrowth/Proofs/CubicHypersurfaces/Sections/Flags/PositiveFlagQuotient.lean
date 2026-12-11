/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus

/-! Original directional derivatives, section vertices and normal flags
under a surjective presentation. The transverse quadratic rank is
preserved in odd characteristic, also over a finite residue field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m R : ℕ}

private theorem quotientPolarValue (L : Vec k n →ₗ[k] Vec k m) (G : Poly k m) (x d : Vec k n) :
    eval x (polar (linearPullback L G) d)=eval (L x) (polar G (L d)) := by
  rw [polar_linearPullback,eval_linearPullback]

/-- The vertex determined by the actual polars of the section is the
whole inverse image of the quotient section vertex. -/
theorem sectionVertexSpace_surjectivePullback (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    (G : Poly k m) (H : Submodule k (Vec k m)) :
    sectionVertexSpace (linearPullback L G) (H.comap L) = (sectionVertexSpace G H).comap L := by
  ext v
  change (L v∈H ∧ ∀ x, L x∈H → eval x (polar (linearPullback L G) v)=0) ↔
    L v∈H ∧ ∀ y∈H, eval y (polar G (L v))=0
  constructor
  · rintro ⟨inH,van⟩
    refine ⟨inH,?_⟩
    intro y hy
    obtain ⟨x,rfl⟩ := onto y
    exact (quotientPolarValue L G x v).symm.trans (van x hy)
  · exact fun ⟨inH,van⟩ ↦ ⟨inH,fun x hx ↦ (quotientPolarValue L G x v).trans (van (L x) hx)⟩

private theorem normalFlag_restrict {F : Poly k n} {G : Poly k m} (L : Vec k n →ₗ[k] Vec k m)
    (polars : ∀ x d, eval x (polar F d)=eval (L x) (polar G (L d))) {A S H : Submodule k (Vec k m)}
    (flag : normalFlag G A S H R) (covers : ∀ y∈S, ∃ v, L v∈S ∧ y-L v∈A)
    (hyperDim : finrank k (H.comap L)+1=n) (rank : finrank k (A.comap L)+R=finrank k (S.comap L)) :
    normalFlag F (A.comap L) (S.comap L) (H.comap L) R := by
  obtain ⟨aS,sH,_,y,Q,_,sym,hyper,grad,rad,_⟩ := flag
  let M := L.toMatrix'
  let T := Mᵀ*(Q*M)
  let z := (dotProductEquiv k (Fin n)).symm ((dotProductEquiv k (Fin m) y).comp L)
  have normal (x : Vec k n) : z ⬝ᵥ x = y ⬝ᵥ L x := by
    change (dotProductEquiv k (Fin n) z) x = _
    rw [show dotProductEquiv k (Fin n) z=_ from (dotProductEquiv k (Fin n)).apply_symm_apply _]
    rfl
  have test (x : Vec k n) : x∈H.comap L ↔ dot z x=0 := by
    change L x ∈ (H : Set _) ↔ z ⬝ᵥ x=0
    rw [hyper,normal]; rfl
  have nz : z≠0 := by
    intro zero
    have full : H.comap L=⊤ := top_unique fun x _ ↦ (test x).mpr (by simp [zero,dot])
    rw [full,finrank_top,finrank_fin_fun] at hyperDim
    omega
  have gram (v x : Vec k n) : v ⬝ᵥ T *ᵥ x=L v ⬝ᵥ Q *ᵥ L x := by
    change v ⬝ᵥ (Mᵀ*(Q*M)) *ᵥ x=_
    rw [←mulVec_mulVec,←mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_transpose]
    simp only [M,LinearMap.toMatrix'_mulVec]
  have symT : T.IsSymm := by simp [T,Matrix.IsSymm,Matrix.transpose_mul,sym.eq,Matrix.mul_assoc]
  refine ⟨Submodule.comap_mono aS,Submodule.comap_mono sH,hyperDim,z,T,nz,symT,Set.ext test,?_,?_,rank⟩
  · intro x hx i
    have g : gradientAt G (L x)=quad Q (L x) • y := funext (grad (L x) hx)
    have value := polars x (Pi.single i 1)
    simp only [eval_polar_eq_dot_gradient] at value
    change (Pi.single i (1:k)) ⬝ᵥ gradientAt F x=L (Pi.single i 1) ⬝ᵥ gradientAt G (L x) at value
    rw [single_dotProduct,one_mul,g,dotProduct_smul,smul_eq_mul,dotProduct_comm _ y,←normal,
      dotProduct_single,mul_one] at value
    change gradientAt F x i=(x ⬝ᵥ T *ᵥ x)*z i
    rw [gram]
    exact value
  · ext x
    change L x∈(A : Set _) ↔ L x∈S ∧ ∀ v, L v∈S → v ⬝ᵥ T *ᵥ x=0
    rw [rad]
    constructor
    · exact fun ⟨hx,h⟩ ↦ ⟨hx,fun v hv ↦ (gram v x).trans (h (L v) hv)⟩
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro s hs
      obtain ⟨v,hv,rem⟩ := covers s hs
      have orth := ((Set.ext_iff.mp rad _).mp rem).2 (L x) hx
      change L x ⬝ᵥ Q *ᵥ (s-L v)=0 at orth
      rw [sym.dotProduct_mulVec_comm,sub_dotProduct,sub_eq_zero] at orth
      exact orth.trans ((gram v x).symm.trans (h v hv))

theorem quotientComap_finrank (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    (U : Submodule k (Vec k m)) : finrank k U+finrank k L.ker=finrank k (U.comap L) := by
  have sub : L.ker ≤ U.comap L := fun v hv ↦ (show L v∈U by rw [LinearMap.mem_ker.mp hv]; exact U.zero_mem)
  have mapped : (U.comap L).map L=U := Submodule.map_comap_eq_of_surjective onto U
  exact (congrArg (fun W : Submodule k (Vec k m) ↦ finrank k W+finrank k L.ker) mapped.symm).trans
    (quotientImage_finrank sub)

/-- The inverse images of the original radical and span give the exact
normal flag on a pullback, with unchanged transverse rank. -/
theorem normalFlag_surjectivePullback (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    {G : Poly k m} {A S H : Submodule k (Vec k m)} (flag : normalFlag G A S H R) :
    normalFlag (linearPullback L G) (A.comap L) (S.comap L) (H.comap L) R := by
  obtain ⟨_,_,hd,_,_,_,_,_,_,_,rank⟩ := (show normalFlag G A S H R from flag)
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  apply normalFlag_restrict L (quotientPolarValue L G) flag
  · intro y hy
    obtain ⟨v,rfl⟩ := onto y
    exact ⟨v,hy,by simpa only [sub_self] using A.zero_mem⟩
  · have := quotientComap_finrank L onto H; omega
  · have := quotientComap_finrank L onto A
    have := quotientComap_finrank L onto S
    omega

/-- A quotient kernel contained in the flag span automatically lies
in the actual transverse radical. The gradient is constant on every
quotient fibre, so polarization of its nonzero normal coordinate kills
each such direction in the restricted quadratic form. -/
theorem normalFlag_quotientKernel_le_radical [NeZero (2:k)] (L : Vec k n →ₗ[k] Vec k m)
    {G : Poly k m} {A S H : Submodule k (Vec k n)} (flag : normalFlag (linearPullback L G) A S H R)
    (inside : L.ker ≤ S) : L.ker ≤ A := by
  obtain ⟨_,_,_,y,Q,ny,sym,_,grad,rad,_⟩ := flag
  obtain ⟨j,nj⟩ : ∃ j,y j≠0 := Function.ne_iff.mp ny
  intro v hv
  have vs := inside hv
  have same (s : Vec k n) (hs : s∈S) : quad Q (s+v)=quad Q s := by
    apply mul_right_cancel₀ nj
    rw [←grad (s+v) (S.add_mem hs vs) j,←grad s hs j]
    change gradientAt (linearPullback L G) (s+v) j=gradientAt (linearPullback L G) s j
    simp only [gradientAt_linearPullback,map_add,LinearMap.mem_ker.mp hv,add_zero]
  have zero : quad Q v=0 := by simpa [quad,dot] using same 0 S.zero_mem
  apply (Set.ext_iff.mp rad v).mpr
  refine ⟨vs,?_⟩
  intro s hs
  have eq := same s hs
  change (s+v) ⬝ᵥ Q *ᵥ (s+v)=s ⬝ᵥ Q *ᵥ s at eq
  change v ⬝ᵥ Q *ᵥ v=0 at zero
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,zero,sym.dotProduct_mulVec_comm (x:=v) (y:=s)] at eq
  apply (mul_eq_zero.mp (show 2*(s ⬝ᵥ Q *ᵥ v)=0 by linear_combination eq)).resolve_left (NeZero.ne (2:k))

/-- A saturated flag descends with the images of its *given* radical
and span, and with exactly the same transverse rank. -/
theorem normalFlag_surjectiveQuotient [NeZero (2:k)] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) {G : Poly k m} {A S H : Submodule k (Vec k n)}
    (flag : normalFlag (linearPullback L G) A S H R) (inside : L.ker ≤ S) :
    normalFlag G (A.map L) (S.map L) (H.map L) R := by
  have ka := normalFlag_quotientKernel_le_radical L flag inside
  have kh := inside.trans flag.2.1
  obtain ⟨_,_,hd,_,_,_,_,_,_,_,rank⟩ := (show normalFlag (linearPullback L G) A S H R from flag)
  obtain ⟨J,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (x) : L (J x)=x := DFunLike.congr_fun inv x
  have diff (x) : x-J (L x)∈L.ker := LinearMap.mem_ker.mpr (by rw [map_sub,right,sub_self])
  have comap (U : Submodule k (Vec k n)) (has : L.ker≤U) : U.comap J=U.map L := by
    ext y
    constructor
    · exact fun h ↦ ⟨J y,h,right _⟩
    · rintro ⟨x,hx,rfl⟩
      change J (L x)∈U
      simpa only [sub_sub_cancel] using U.sub_mem hx (has (diff x))
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have da := quotientImage_finrank ka
  have ds := quotientImage_finrank inside
  have dh := quotientImage_finrank kh
  have lift (x d : Vec k m) : eval x (polar G d)=eval (J x) (polar (linearPullback L G) (J d)) := by
    rw [quotientPolarValue,right,right]
  rw [←comap A ka,←comap S inside,←comap H kh]
  apply normalFlag_restrict J lift flag
  · intro x hx
    exact ⟨L x,show J (L x)∈S by simpa only [sub_sub_cancel] using S.sub_mem hx (inside (diff x)),ka (diff x)⟩
  · rw [comap H kh]; omega
  · rw [comap A ka,comap S inside]; omega

theorem positiveBinaryFlag_surjectivePullback (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    {G : Poly k m} {H : Submodule k (Vec k m)} (positive : positiveBinaryFlag G H) :
    positiveBinaryFlag (linearPullback L G) (H.comap L) := by
  obtain ⟨A,S,R,flag,size,rank,d,hd,x,hx,active⟩ := positive
  obtain ⟨v,rfl⟩ := onto d
  obtain ⟨z,rfl⟩ := onto x
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have ds := quotientComap_finrank L onto S
  exact ⟨A.comap L,S.comap L,R,normalFlag_surjectivePullback L onto flag,by omega,rank,
    v,hd,z,hx,(quotientPolarValue L G z v).trans_ne active⟩

/-- The geometric output witness descends along with its flag. The
result is on the prescribed quotient hyperplane. -/
theorem positiveBinaryFlag_of_saturatedFlag [NeZero (2:k)] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) {G : Poly k m} {H : Submodule k (Vec k m)}
    {A S : Submodule k (Vec k n)} (flag : normalFlag (linearPullback L G) A S (H.comap L) R)
    (inside : L.ker≤S) (size : finrank k S+3=n) (rank : 3≤R)
    (out : ∃ d∈S, ∃ x∈H.comap L, eval x (polar (linearPullback L G) d)≠0) :
    positiveBinaryFlag G H := by
  obtain ⟨d,hd,x,hx,active⟩ := out
  have descended := normalFlag_surjectiveQuotient L onto flag inside
  rw [Submodule.map_comap_eq_of_surjective onto H] at descended
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have ds := quotientImage_finrank inside
  exact ⟨A.map L,S.map L,R,descended,by omega,rank,L d,⟨d,hd,rfl⟩,L x,hx,
    (quotientPolarValue L G x d).symm.trans_ne active⟩

end DimensionGrowth
