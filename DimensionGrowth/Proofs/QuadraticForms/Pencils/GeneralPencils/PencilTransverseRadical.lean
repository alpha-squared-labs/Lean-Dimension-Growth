/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalSpan
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! At a nonzero singular normal direction q the two translated endpoint
conditions exclude shifts parallel to q. On each transverse normal shift
the free-scale compatibility imposes the full radical dimension on d. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {m : ℕ}

/-- One retained endpoint already forces the normal displacement to be
transverse to a nonzero singular direction. -/
theorem transverse_of_regularEndpoint (P : Pencil k m) (q p : Vec k 2) (nq : q≠0)
    (singular : (P.matrix q).det=0) {s a : k} (openEnd : (P.matrix (s • q+a • p)).det≠0) :
    q 0*p 1-q 1*p 0≠0 := by
  intro dep
  obtain ⟨c,repr⟩ : ∃ c : k,p=c • q := by
    by_cases np : p=0
    · exact ⟨0,by simp [np]⟩
    obtain ⟨c,_,eq⟩ := Pencil.binaryProportional nq np dep
    exact ⟨c,eq⟩
  apply openEnd
  rw [repr,smul_smul,←add_smul,show P.matrix ((s+a*c) • q)=(s+a*c) • P.matrix q by
    simpa using P.matrix_combination q q (s+a*c) 0,det_smul,singular,mul_zero]

/-- The radical of a member and the kernel of an independent member of a
regular pencil intersect trivially, over the field of the two directions. -/
theorem transverseRadical_injective (P : Pencil k m) (reg : P.regular) (q p : Vec k 2)
    (apart : q 0*p 1-q 1*p 0≠0) :
    Function.Injective ((P.matrix p).mulVecLin.domRestrict (P.matrix q).mulVecLin.ker) := by
  obtain ⟨s,unit⟩ := reg
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr unit))
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply Subtype.ext
  apply inj
  change (P.matrix s) *ᵥ x.val=(P.matrix s) *ᵥ 0
  obtain ⟨a,b,repr⟩ := Pencil.parameterCoordinates q p apart s
  rw [repr,P.matrix_combination,add_mulVec,smul_mulVec,smul_mulVec,show (P.matrix q) *ᵥ x.val=0 from x.property,
    show (P.matrix p) *ᵥ x.val=0 from hx,smul_zero,smul_zero,add_zero,mulVec_zero]

/-- Testing the displacement twist on any subspace of the radical imposes
its full dimension in independent conditions for each transverse direction. -/
theorem transverseDisplacement_dimension [Infinite k] [NeZero (2:k)] (P : Pencil k m) (reg : P.regular)
    (q p : Vec k 2) (apart : q 0*p 1-q 1*p 0≠0) (T : Submodule k (Vec k m)) (sub : T≤(P.matrix q).mulVecLin.ker) :
    dimAtMost {d : Vec k m | ∀ w∈T,
      dot ((2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i))) w=0} (m-finrank k T : ℕ) := by
  let J := (P.matrix p).mulVecLin.domRestrict T
  have inj : Function.Injective J := by
    intro x y eq
    have same := transverseRadical_injective P reg q p apart (a₁:=⟨x.val,sub x.property⟩)
      (a₂:=⟨y.val,sub y.property⟩) eq
    exact Subtype.ext (congrArg (fun z : (P.matrix q).mulVecLin.ker ↦ z.val) same)
  have dimJ : finrank k J.range=finrank k T := LinearMap.finrank_range_of_inj inj
  let W := coordinateAnnihilator J.range
  have dim : finrank k W=m-finrank k T := by
    have total := coordinateAnnihilator_rank J.range
    change finrank k J.range+finrank k W=m at total
    omega
  rw [←dim]
  apply fibreDimension_of_sub_mem W
  intro d hd e he
  apply (mem_coordinateAnnihilator _ _).mpr
  rintro _ ⟨w,rfl⟩
  have first := hd w.val w.property
  have last := he w.val w.property
  have sym : (P.matrix p).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have asDot (a b : Vec k m) : dot a b=a ⬝ᵥ b := rfl
  simp only [asDot,add_dotProduct,smul_dotProduct,smul_eq_mul] at first last
  change (d-e) ⬝ᵥ (P.matrix p) *ᵥ w.val=0
  rw [sub_dotProduct,sym.dotProduct_mulVec_comm (x:=d),sym.dotProduct_mulVec_comm (x:=e),
    dotProduct_comm w.val ((P.matrix p) *ᵥ d),dotProduct_comm w.val ((P.matrix p) *ᵥ e)]
  apply (mul_eq_zero.mp _).resolve_left (NeZero.ne (2:k))
  linear_combination first-last

/-- The actual displacement twist vanishes on the radical only in an affine
set of dimension at most the tangent rank, for each transverse p. -/
theorem freeRayDisplacement_dimension [Infinite k] [NeZero (2:k)] (P : Pencil k m) (reg : P.regular)
    (q p : Vec k 2) (apart : q 0*p 1-q 1*p 0≠0) :
    dimAtMost {d : Vec k m | ∀ w, (P.matrix q) *ᵥ w=0 →
      dot ((2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i))) w=0} (P.matrix q).rank := by
  let T := (P.matrix q).mulVecLin.ker
  have dim := (P.matrix q).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dim
  have eq : m-finrank k T=(P.matrix q).rank := by dsimp [T]; omega
  rw [←eq]
  exact transverseDisplacement_dimension P reg q p apart T le_rfl

end DimensionGrowth.Pencil
