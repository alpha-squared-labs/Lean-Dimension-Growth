/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightAdmissibleOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldTsenZeros
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The degree-six determinant cuts out at most six geometric lines,
including when all the roots are conjugate or repeated. -/
public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular
theorem binary_rootLines {K : Type} [Field K] [IsAlgClosed K] {D : Poly K 2} {d : ℕ} (pos : 0<d)
    (hom : D.IsHomogeneous d) (nz : D≠0) :
    ∃ S : Finset (Point K 2), S.card≤d ∧ ∀ t : Vec K 2, eval t D=0 ↔ ∃ γ∈S,t∈γ.submodule := by
  obtain ⟨finite,lim⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0) hom nz pos)
  rw [idealPoints_span_form] at finite lim
  let S := finite.toFinset
  have mk {t : Vec K 2} (nt : t≠0) : Projectivization.mk K t nt ∈ S ↔ eval t D=0 := by
    rw [show Projectivization.mk K t nt∈S ↔ Projectivization.mk K t nt∈hypersurface D from finite.mem_toFinset]
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K t nt
    change (a:K) • t=(Projectivization.mk K t nt).rep at rep
    change eval (Projectivization.mk K t nt).rep D=0 ↔ _
    rw [←rep,hom.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ a.ne_zero)]
  have origin : eval (0 : Vec K 2) D=0 := by simpa [zero_pow pos.ne'] using hom.eval_smul (0:K) 0
  obtain ⟨v,nv,root⟩ := FunctionFieldTsen.exists_nonzero_common_zero (fun _ : Fin 1 ↦ D) (fun _ ↦ origin) (by simp)
  refine ⟨S,by simpa only [S,←Set.ncard_eq_toFinset_card] using lim,?_⟩
  intro t
  constructor
  · intro zero
    by_cases nt : t=0
    · exact ⟨_,(mk nv).mpr (root 0),nt ▸ Submodule.zero_mem _⟩
    · exact ⟨_,(mk nt).mpr zero,Submodule.mem_span_singleton_self _⟩
  · rintro ⟨γ,hγ,mem⟩
    rw [γ.submodule_eq,Submodule.mem_span_singleton] at mem
    obtain ⟨a,rfl⟩ := mem
    have val : eval γ.rep D=0 := finite.mem_toFinset.mp hγ
    rw [hom.eval_smul,val,mul_zero]

theorem memberDeterminant_homogeneous {k : Type} [Field k] {m : ℕ} (P : Pencil k m) :
    (pencilPolynomial P).det.IsHomogeneous m :=
  detHom _ (fun i j ↦ by
    change (X (0 : Fin 2)*C (P.M₀ i j)+X 1*C (P.M₁ i j)).IsHomogeneous 1
    rw [mul_comm (X 0),mul_comm (X 1)]
    exact ((isHomogeneous_X k _).C_mul _).add ((isHomogeneous_X k _).C_mul _))

theorem memberDeterminant_eval {k : Type} [Field k] {m : ℕ} (P : Pencil k m) (t : Vec k 2) :
    eval t (pencilPolynomial P).det=(P.matrix t).det := by rw [RingHom.map_det,Pencil.eval_matrix]

theorem memberDeterminant_nonzero {k : Type} [Field k] {m : ℕ} (P : Pencil k m) (reg : P.regular) :
    (pencilPolynomial P).det≠0 := by
  obtain ⟨t,unit⟩ := reg
  exact fun z ↦ unit (by rw [←memberDeterminant_eval,z,map_zero])

theorem determinant_homogeneous {k : Type} [Field k] (P : Pencil k 6) :
    (pencilPolynomial P).det.IsHomogeneous 6 := memberDeterminant_homogeneous P

theorem determinant_eval {k : Type} [Field k] (P : Pencil k 6) (t : Vec k 2) :
    eval t (pencilPolynomial P).det=(P.matrix t).det := memberDeterminant_eval P t

theorem determinant_nonzero {k : Type} [Field k] (P : Pencil k 6) (reg : P.regular) :
    (pencilPolynomial P).det≠0 := memberDeterminant_nonzero P reg

end DimensionGrowth.SixRegular
