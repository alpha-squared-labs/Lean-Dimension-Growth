/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel

/-! Ground-field recovery of the planes and the actual section vertex
in the single nonzero square branch. None of the output coordinates
or the chosen transverse point have to be defined over the ground field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] {n : ℕ}

theorem geometricPlaneAction_baseSpace (σ : Alg K ≃ₐ[K] Alg K) (H : Submodule K (Vec K n)) :
    geometricPlaneAction n σ (baseSpace H) = baseSpace H := by
  rw [baseSpace,geometricPlaneAction_span,Set.image_image]
  congr 1
  exact congrArg (fun g : Vec K n → Vec (Alg K) n ↦ g '' (H : Set _))
    (funext fun x ↦ funext fun j ↦ σ.commutes (x j))

private theorem conjugatePolar_eval (σ : Alg K ≃ₐ[K] Alg K) (F : Poly K n) (s x : Vec (Alg K) n) :
    eval (extendVec σ.toRingHom x) (polar (geometric F) (extendVec σ.toRingHom s)) =
      σ (eval x (polar (geometric F) s)) := by
  have fixed : MvPolynomial.map σ.toRingHom (geometric F)=geometric F := by
    rw [geometric,MvPolynomial.map_map]
    exact congrArg (fun φ : K →+* Alg K ↦ MvPolynomial.map φ F) (RingHom.ext σ.commutes)
  have e := evalPolar_extension σ.toRingHom (geometric F) x s
  rw [fixed] at e
  exact e.symm

/-- Once the span descends, its transverse radical descends using the
same ground-field Hessian. The normal hyperplane may still be geometric. -/
theorem normalFlag_radical_descends [CharZero K] {F : Poly K n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule (Alg K) (Vec (Alg K) n)} {r : ℕ}
    (flag : normalFlag (geometric F) A S H r) (desc : baseSpace (planeFieldPoints K S)=S) :
    baseSpace (planeFieldPoints K A)=A := by
  obtain ⟨j,rad⟩ := normalFlags_commonTransverseMatrix F hom H flag.2.2.1
  apply baseSpace_of_galoisStable A
  intro σ
  have stable : geometricPlaneAction n σ S = S := desc ▸ geometricPlaneAction_baseSpace σ (planeFieldPoints K S)
  apply congrArg (fun P : Submodule (Alg K) (Vec (Alg K) n) ↦ (P : Set (Vec (Alg K) n)))
    (a₁:=geometricPlaneAction n σ A) (a₂:=A)
  rw [rad A S r flag,restrictedMatrixRadical_conjugate,stable]

/-- An intrinsic singular span descends over a perfect field when its
hyperplane descends. -/
theorem intrinsicNormalFlag_span_descends [IsGalois K (Alg K)] {F : Poly K n}
    {A S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)} {r : ℕ}
    (flag : normalFlag (geometric F) A S (baseSpace H) r)
    (intrinsic : (S : Set (Vec (Alg K) n)) =
      {x | x∈baseSpace H ∧ ∀ w∈baseSpace H, eval x (polar (geometric F) w)=0}) :
    baseSpace (planeFieldPoints K S)=S := by
  have stable (σ : Alg K ≃ₐ[K] Alg K) : geometricPlaneAction n σ S = S := by
    have other := normalFlag_conjugate σ F flag
    rw [geometricPlaneAction_baseSpace] at other
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ S)
    intro x hx
    exact (Set.ext_iff.mp intrinsic x).mpr ⟨other.2.1 hx,fun w hw ↦ normalFlag_sectionTangents other hx hw⟩
  exact baseSpace_of_galoisStable S (fun σ ↦ congrArg SetLike.coe (stable σ))

/-- An intrinsic singular span and the radical of its transverse quadratic
form descend together if the hyperplane itself descends. -/
theorem intrinsicNormalFlag_descends [CharZero K] {F : Poly K n} (hom : F.IsHomogeneous 3)
    {A S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)} {r : ℕ}
    (flag : normalFlag (geometric F) A S (baseSpace H) r)
    (intrinsic : (S : Set (Vec (Alg K) n)) =
      {x | x∈baseSpace H ∧ ∀ w∈baseSpace H, eval x (polar (geometric F) w)=0}) :
    baseSpace (planeFieldPoints K S)=S ∧ baseSpace (planeFieldPoints K A)=A := by
  have desc := intrinsicNormalFlag_span_descends flag intrinsic
  exact ⟨desc,normalFlag_radical_descends hom flag desc⟩

/-- The hyperplane cut out by the square output also descends. On the
original hyperplane it is the common zero locus of the polars from S. -/
theorem squareOutput_kernelPlane_descends [CharZero K] {F : Poly K n} {S : Submodule (Alg K) (Vec (Alg K) n)}
    {H : Submodule K (Vec K n)} (desc : baseSpace (planeFieldPoints K S)=S)
    (f : Vec (Alg K) n →ₗ[Alg K] Alg K) (p : Vec (Alg K) n)
    (square : ∀ s∈S, ∀ x∈baseSpace H, eval x (polar (geometric F) s)=(f x)^2*eval p (polar (geometric F) s))
    (active : ∃ s∈S, eval p (polar (geometric F) s)≠0) :
    baseSpace (planeFieldPoints K (baseSpace H ⊓ f.ker))=baseSpace H ⊓ f.ker := by
  let T := baseSpace H ⊓ f.ker
  obtain ⟨a,ha,na⟩ := active
  apply baseSpace_of_galoisStable T
  intro σ
  apply congrArg (fun P : Submodule (Alg K) (Vec (Alg K) n) ↦ (P : Set (Vec (Alg K) n)))
    (a₁:=geometricPlaneAction n σ T) (a₂:=T)
  apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ T)
  rintro _ ⟨x,hx,rfl⟩
  have cx : extendVec σ.toRingHom x∈baseSpace H := geometricPlaneAction_baseSpace σ H ▸
    (show extendVec σ.toRingHom x∈geometricPlaneAction n σ (baseSpace H) from ⟨x,hx.1,rfl⟩)
  have sa : geometricPlaneAction n σ S = S := desc ▸ geometricPlaneAction_baseSpace σ (planeFieldPoints K S)
  obtain ⟨s,hs,eq⟩ : a ∈ geometricPlaneAction n σ S := by rwa [sa]
  have v := conjugatePolar_eval σ F s x
  rw [show extendVec σ.toRingHom s=a from eq,square a ha _ cx,square s hs x hx.1,show f x=0 from hx.2,
    zero_pow (by decide : 2 ≠ 0),zero_mul,map_zero] at v
  exact ⟨cx,(pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp v).resolve_right na)⟩

/-- A vertex direction of a homogeneous cubic section is a singular
point of that section. Both the point and the test directions lie in H. -/
theorem sectionVertex_tangentVanishing_of_odd [Infinite K] [NeZero (2:K)] {F : Poly K n} (hom : F.IsHomogeneous 3)
    {H : Submodule K (Vec K n)} {v : Vec K n} (hv : v∈sectionVertexSpace F H)
    {w : Vec K n} (hw : w∈H) : eval v (polar F w)=0 := by
  have van := (hessian_doublePolar F w v v).trans
    (polar_vanishes_on_subspace (F:=polar F v) (U:=H) hv.2 hw v hv.1)
  rw [cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul] at van
  exact (eval_polar_eq_dot_gradient ..).trans ((mul_eq_zero.mp van).resolve_left (NeZero.ne (2:K)))

/-- A vertex direction of a homogeneous cubic section is a singular
point of that section. Both the point and the test directions lie in H. -/
theorem sectionVertex_tangentVanishing [CharZero K] {F : Poly K n} (hom : F.IsHomogeneous 3)
    {H : Submodule K (Vec K n)} {v : Vec K n} (hv : v∈sectionVertexSpace F H)
    {w : Vec K n} (hw : w∈H) : eval v (polar F w)=0 :=
  sectionVertex_tangentVanishing_of_odd hom hv hw

/-- In the single-square case the full vertex of the original
hyperplane section has codimension one in the recovered singular span. -/
theorem squareOutput_originalVertex [CharZero K] {F : Poly K n} (hom : F.IsHomogeneous 3)
    {S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)}
    (intrinsic : (S : Set (Vec (Alg K) n)) =
      {x | x∈baseSpace H ∧ ∀ w∈baseSpace H, eval x (polar (geometric F) w)=0})
    (f : Vec (Alg K) n →ₗ[Alg K] Alg K) (p : Vec (Alg K) n) (ph : p∈baseSpace H)
    (square : ∀ s∈S, ∀ x∈baseSpace H, eval x (polar (geometric F) s)=(f x)^2*eval p (polar (geometric F) s))
    (active : ∃ s∈S, eval p (polar (geometric F) s)≠0) :
    baseSpace (sectionVertexSpace F H)≤S ∧ finrank K (sectionVertexSpace F H)+1=finrank (Alg K) S := by
  let G := geometric F
  let E := sectionVertexSpace G (baseSpace H)
  let g := (dotProductEquiv (Alg K) (Fin n) (gradientAt G p)).comp S.subtype
  have value (s : S) : g s=eval p (polar G s.val) := by
    rw [eval_polar_eq_dot_gradient]
    exact dotProduct_comm (gradientAt G p) s.val
  have eS : E≤S := fun x hx ↦ (Set.ext_iff.mp intrinsic x).mpr
    ⟨hx.1,fun w hw ↦ sectionVertex_tangentVanishing (hom.map _) hx hw⟩
  have ker : g.ker.map S.subtype=E := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨((Set.ext_iff.mp intrinsic v.val).mp v.property).1,fun z hz ↦ ?_⟩
      apply (square v.val v.property z hz).trans
      change (f z)^2*eval p (polar G v.val)=0
      rw [← value v,show g v=0 from hv,mul_zero]
    · intro hx
      let v : S := ⟨x,eS hx⟩
      exact ⟨v,(value v).trans (hx.2 p ph),rfl⟩
  have ng : g≠0 := by
    obtain ⟨s,hs,ns⟩ := active
    exact fun h ↦ ns ((value ⟨s,hs⟩).symm.trans (DFunLike.congr_fun h ⟨s,hs⟩))
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ng
  have bc := sectionVertex_baseChange F hom H
  change baseSpace (sectionVertexSpace F H) = E at bc
  rw [← Submodule.finrank_map_subtype_eq,ker,← bc,baseSpace_finrank] at dim
  exact ⟨bc ▸ eS,dim⟩

end DimensionGrowth
