/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryBaseLineMixedRanks
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels

/-! Along the base line of `Claim.singleLineSmallFibers` the transverse Jacobian is a two-column
linear pencil. A finite general fibre and the bound on nonzero fibres
exclude its two possible rank-one degeneracies. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.QuaternaryBaseFrame
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f : ℕ} {M : NormalForms k 4 f}

omit [IsAlgClosed k] [NeZero (2:k)] in
/-- On some normal slice the two tangential columns are independent,
since a kernel direction would generate a line in a finite fibre. -/
theorem finite_injectiveColumns [Infinite k] (D : QuaternaryBaseFrame M) (gen : M.genericallyFinite) :
    ∃ x,Function.Injective (D.columns x) := by
  obtain ⟨g,⟨s,good⟩,finite⟩ := gen
  obtain ⟨⟨x,z⟩,rfl⟩ := D.source.surjective s
  refine ⟨x,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro v hv
  by_contra nz
  let line (a : k) := D.source (x,z+a • v)
  have inj : Function.Injective line := fun a b eq ↦ smul_left_injective k nz
    (add_left_cancel (congrArg Prod.snd (D.source.injective eq)))
  have inside : line '' Set.univ⊆M.fiber (M.mapValue (D.source (x,z))) := by
    rintro _ ⟨a,_,rfl⟩
    change M.mapValue (D.source (x,z+a • v))=M.mapValue (D.source (x,z))
    rw [D.split_columns,D.split_columns x z,map_add,map_smul,hv,smul_zero,add_zero]
  exact Set.infinite_univ (Set.Finite.of_finite_image ((finite _ good).subset inside) inj.injOn)

omit [NeZero (2:k)] in
theorem transverse_no_common_kernel (D : QuaternaryBaseFrame M)
    (base : ∀ x z,M.mapValue (D.source (x,z))=0 ↔ x=0)
    (small : ∀ y≠0,affineDim (M.fiber y)≤1) {x : Vec k 2} (nz : x≠0) :
    ¬∀ z,D.transverse z x=0 := by
  intro dead
  let y := M.mapValue (D.source (x,0))
  have active : y≠0 := fun hy ↦ nz ((base x 0).mp hy)
  let P := (LinearMap.snd k (Vec k 2) (Vec k 2)).comp D.source.symm.toLinearMap
  have image : P '' M.fiber y=Set.univ := Set.eq_univ_of_forall fun z ↦ ⟨D.source (x,z),by
    change M.mapValue (D.source (x,z))=y
    rw [D.split_columns,←D.transverse_apply,dead,add_zero],D.source.symm_apply_apply (x,z) |> congrArg Prod.snd⟩
  have dim := (linearImage_affineDim_le P (M.fiber y)).trans (small y active)
  rw [image,affineDim_univ] at dim
  exact (by decide : ¬(2:WithBot ℕ∞)≤1) dim

private def transverseEntry (D : QuaternaryBaseFrame M) (i : Fin f) (j : Fin 2) : Poly k 2 :=
  functionalPolynomial ((LinearMap.proj i).comp (D.columns (Pi.single j 1)))

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem transverseEntry_eval (D : QuaternaryBaseFrame M) (z : Vec k 2) (i : Fin f) (j : Fin 2) :
    eval z (D.transverseEntry i j)=(D.transverse z).toMatrix' i j := by
  rw [LinearMap.toMatrix'_apply,D.transverse_apply]
  exact eval_functionalPolynomial _ z

omit [NeZero (2:k)] in
private theorem transverse_nonzero_minor (D : QuaternaryBaseFrame M) (gen : M.genericallyFinite)
    (base : ∀ x z,M.mapValue (D.source (x,z))=0 ↔ x=0) (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    ∃ i h j l,D.transverseEntry i j*D.transverseEntry h l-D.transverseEntry h j*D.transverseEntry i l≠0 := by
  by_contra! zero
  have both := binaryLinearPencil_dichotomy D.transverse D.transverseEntry (fun _ _ ↦ functionalPolynomial_hom _)
    D.transverseEntry_eval (fun i h j l ↦ sub_eq_zero.mp (zero i h j l))
  rcases both with ⟨w,nw,maps⟩|⟨x,nx,kernel⟩
  · obtain ⟨x,inj⟩ := D.finite_injectiveColumns gen
    have inside : (D.columns x).range≤k ∙ w := by rintro _ ⟨z,rfl⟩;exact D.transverse_apply z x ▸ maps z x
    have dim := Submodule.finrank_mono inside
    rw [finrank_span_singleton nw,LinearMap.finrank_range_of_inj inj,finrank_fin_fun] at dim
    omega
  · exact D.transverse_no_common_kernel base small nx kernel

omit [IsAlgClosed k] in
/-- In adapted coordinates the actual derivative at (0,z) discards the
last two coordinates and acts on the first two by the transverse pencil. -/
theorem jacobian_base_apply (D : QuaternaryBaseFrame M) (base : ∀ z,M.mapValue (D.source (0,z))=0)
    (z x y : Vec k 2) : jacobian M.outputs (D.source (0,z)) *ᵥ D.source (x,y)=D.transverse z x := by
  funext i
  change (jacobian M.outputs (D.source (0,z))).row i ⬝ᵥ D.source (x,y)=_
  rw [M.jacobian_quadric_row]
  have val := quadric_normalIncrement (M.quadratic i) (D.source (x,y)) (D.source (0,z))
  rw [←map_add,show (x,y)+(0,z)=(x,y+z) from Prod.ext (add_zero _) rfl] at val
  change M.mapValue (D.source (x,y+z)) i=M.mapValue (D.source (x,y)) i+_+M.mapValue (D.source (0,z)) i at val
  rw [D.split_columns,D.split_columns x y,base,map_add] at val
  simp only [Pi.add_apply,Pi.zero_apply,add_zero] at val
  rw [D.transverse_apply]
  linear_combination -val

/-- There are at most two exceptional projective directions, counting
neither multiplicities nor conjugates twice. The Jacobian has rank two
off their lines and has positive rank at every nonzero base vector. -/
theorem baseJacobian_strata (D : QuaternaryBaseFrame M) (gen : M.genericallyFinite)
    (base : ∀ x z,M.mapValue (D.source (x,z))=0 ↔ x=0) (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    ∃ E : Finset (Point k 2), E.card≤2 ∧ ∀ z : Vec k 2,
      (jacobian M.outputs (D.source (0,z))).rank≤2 ∧
      (z≠0 → 1≤(jacobian M.outputs (D.source (0,z))).rank) ∧
      ((∀ p∈E,z∉p.submodule) → (jacobian M.outputs (D.source (0,z))).rank=2) := by
  obtain ⟨i,h,j,l,nz⟩ := D.transverse_nonzero_minor gen base small
  let G := D.transverseEntry
  let Q := G i j*G h l-G h j*G i l
  have lin (r s) : (G r s).IsHomogeneous 1 := functionalPolynomial_hom _
  have hom : Q.IsHomogeneous 2 := ((lin i j).mul (lin h l)).sub ((lin h j).mul (lin i l))
  obtain ⟨E,card,roots⟩ := SixRegular.binary_rootLines (by decide : 0<2) hom nz
  obtain ⟨x₀,inj⟩ := D.finite_injectiveColumns gen
  refine ⟨E,card,fun z ↦ ?_⟩
  let J := jacobian M.outputs (D.source (0,z))
  have val (x y) : J *ᵥ D.source (x,y)=D.transverse z x := D.jacobian_base_apply (fun u ↦ (base 0 u).mpr rfl) z x y
  have eq : J.mulVecLin.range=(D.transverse z).range := by
    ext v
    constructor
    · rintro ⟨p,rfl⟩;obtain ⟨⟨x,y⟩,rfl⟩ := D.source.surjective p;exact ⟨x,(val x y).symm⟩
    · rintro ⟨x,rfl⟩;exact ⟨D.source (x,0),val x 0⟩
  have rank : J.rank=finrank k (D.transverse z).range := by rw [←finrank_range_mulVecLin,eq]
  have cap : finrank k (D.transverse z).range≤2 := ((D.transverse z).finrank_range_le).trans_eq (finrank_fin_fun k)
  refine ⟨rank.le.trans cap,fun active ↦ ?_,fun off ↦ ?_⟩
  · have witness : D.transverse z x₀≠0 := fun zero ↦ active (inj ((D.transverse_apply z x₀).symm.trans (zero.trans (D.columns x₀).map_zero.symm)))
    have pos := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=(D.transverse z).range)).mpr
      ⟨⟨_,LinearMap.mem_range_self _ x₀⟩,fun h ↦ witness (congrArg Subtype.val h)⟩
    exact pos.trans_eq rank.symm
  · have ne : eval z Q≠0 := fun zero ↦ (roots z).mp zero |>.elim fun p hp ↦ off p hp.1 hp.2
    let A := (D.transverse z).toMatrix'
    have det : (A.submatrix ![i,h] ![j,l]).det≠0 := by
      rw [det_fin_two]
      simpa [Q,G,A,D.transverseEntry_eval,mul_comm] using ne
    have lo : 2≤A.rank := by simpa only [rank_of_det_ne_zero det,Fintype.card_fin] using A.rank_submatrix_le ![i,h] ![j,l]
    rw [←finrank_range_mulVecLin,show A.mulVecLin=D.transverse z from LinearMap.mulVecLin_toMatrix' _] at lo
    exact rank.trans (le_antisymm cap lo)

end DimensionGrowth.QuaternaryBaseFrame
