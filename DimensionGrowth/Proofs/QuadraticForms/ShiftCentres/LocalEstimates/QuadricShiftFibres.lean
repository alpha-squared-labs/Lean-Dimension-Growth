/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! Fibres of the rank-at-most-two displacement locus in the quadric-span count in effective rank
at least ten. On the normal hyperplane a low-rank displacement outside the section vertex cannot
send a tangential vector to the nonzero hyperplane normal. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n R : ℕ}

/-- If the quadratic polar is nonzero on H and has global rank at
most two, each vector in the radical of its restriction to H belongs
to its full kernel. -/
theorem lowHessian_sectionRadical {F : Poly k n} (hom : F.IsHomogeneous 3)
    [NeZero (2:k)] {H : Submodule k (Vec k n)} {h : Vec k n}
    (inside : h ∈ H) (outside : h ∉ sectionVertex F H) (low : (hessian F h).rank ≤ 2) :
    restrictedMatrixRadical (hessian F h) H ≤ (hessian F h).mulVecLin.ker := by
  let M := hessian F h
  let D := restrictedMatrixRadical M H
  have proper : D < H := lt_of_le_of_ne inf_le_left (fun eq ↦ outside ⟨inside,fun x hx ↦ by
    have hxD : x ∈ D := eq ▸ hx
    have van := ((mem_restrictedMatrixRadical M H x).mp hxD).2 x hx
    have val := (quadricHessian_spec (cubicPolar_homogeneous hom h)).2.2 x
    rw [← show cubicHessianMap F h = M from cubicHessianMap_apply hom h] at van
    exact (mul_eq_zero.mp (val.symm.trans van)).resolve_left (NeZero.ne (2:k))⟩)
  have less := Submodule.finrank_lt_finrank_of_lt proper
  have rk := restrictedMatrix_rank_lower M (hessian_isSymm F h) H
  change finrank k H - finrank k D + 2*finrank k (D.map M.mulVecLin) ≤ M.rank at rk
  change M.rank ≤ 2 at low
  have zero : D.map M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro x hx
  exact show M *ᵥ x = 0 from show M.mulVecLin x ∈ (⊥ : Submodule k (Vec k n)) from
    zero ▸ (Submodule.mem_map_of_mem hx : M.mulVecLin x ∈ D.map M.mulVecLin)

/-- Restricting one argument of a bilinear form on S to T enlarges
the radical by at most the codimension of T in S. -/
theorem transverseOrthogonal_finrank (Q : Mat k n) (S T : Submodule k (Vec k n)) (incl : T ≤ S) :
    let U := S ⊓ (coordinateAnnihilator T).comap Q.mulVecLin
    finrank k U + finrank k T ≤ finrank k (restrictedMatrixRadical Q S) + finrank k S := by
  intro U
  let W := T.comap S.subtype
  let f : U →ₗ[k] Dual k S := (S.subtype.dualMap.comp (dotProductEquiv k (Fin n)).toLinearMap).comp
    (Q.mulVecLin.comp U.subtype)
  have im : f.range ≤ W.dualAnnihilator := by
    rintro _ ⟨u,rfl⟩
    exact (W.mem_dualAnnihilator _).mpr (fun t ht ↦ (mem_coordinateAnnihilator T _).mp u.property.2 t ht)
  have ker : f.ker.map U.subtype ≤ restrictedMatrixRadical Q S := by
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_restrictedMatrixRadical Q S _).mpr ⟨x.property.1,fun z hz ↦
      (dotProduct_comm _ _).trans (DFunLike.congr_fun (show f x=0 from hx) (⟨z,hz⟩ : S))⟩
  have r := Submodule.finrank_mono im
  have a := Submodule.finrank_mono ker
  rw [Submodule.finrank_map_subtype_eq] at a
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have size := (Submodule.comapSubtypeEquivOfLe incl).finrank_eq
  change finrank k W = finrank k T at size
  have rk := f.finrank_range_add_finrank_ker
  omega

/-- On the normal hyperplane S is totally isotropic for the displacement
Hessian. Its image rank therefore counts twice in the ambient rank. -/
theorem normalFlag_onHessian_imageRank [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) {h : Vec k n} (inside : h ∈ H) :
    2*finrank k (S.map (hessian F h).mulVecLin) ≤ (hessian F h).rank := by
  obtain ⟨_,_,_,y,Q,_,sym,hyper,grad,_,_⟩ := flag
  let M := hessian F h
  have normal : h ⬝ᵥ y = 0 := (dotProduct_comm _ _).trans ((Set.ext_iff.mp hyper h).mp inside)
  have isotropic : restrictedMatrixRadical M S = S := by
    apply le_antisymm inf_le_left
    intro x hx
    apply (mem_restrictedMatrixRadical M S x).mpr
    refine ⟨hx,fun z hz ↦ ?_⟩
    change z ⬝ᵥ hessian F h *ᵥ x = 0
    rw [cubicHessian_triple_swap hom h z x,normalGradient_hessianPair hom sym grad hz hx,
      dotProduct_smul,smul_eq_mul,normal,mul_zero]
  have rank := restrictedMatrix_rank_lower M (hessian_isSymm F h) S
  dsimp only at rank
  rwa [isotropic,Nat.sub_self,zero_add] at rank

/-- Above one normal parameter the entire low-rank fibre lies in an
explicit affine subspace p+U. The space U contains the radical A and can
gain at most one dimension. Either an active A-direction at p or a zero
cross block forces U to be A. -/
theorem lowHessian_normalFibre_enclosure [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (W : Set (Vec k n)) (inside : ∀ h ∈ W, h ∈ H ∧ h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2)
    (same : ∀ h ∈ W, ∀ p ∈ W, h-p ∈ S) (p : Vec k n) (hp : p ∈ W) :
    ∃ U : Submodule k (Vec k n), A ≤ U ∧ finrank k U ≤ finrank k A+1 ∧
      (∀ x ∈ W, x-p ∈ U) ∧ ((∃ a ∈ A, hessian F p *ᵥ a ≠ 0) → U ≤ A) ∧
      ((∀ s ∈ S, hessian F p *ᵥ s = 0) → U ≤ A) := by
  have rk := normalFlag_onHessian_imageRank hom flag (inside p hp).1
  obtain ⟨aS,incl,_,y,Q,ny,sym,hyper,grad,rad,rank⟩ := flag
  have normal (x : Vec k n) (hx : x ∈ H) : x ⬝ᵥ y = 0 :=
    (dotProduct_comm _ _).trans ((Set.ext_iff.mp hyper x).mp hx)
  let M := hessian F p
  let T := S ⊓ M.mulVecLin.ker
  have tsize := subspace_map_nullity M.mulVecLin S
  change finrank k (S.map M.mulVecLin) + finrank k T = finrank k S at tsize
  change 2*finrank k (S.map M.mulVecLin) ≤ M.rank at rk
  have low : M.rank ≤ 2 := (inside p hp).2.2
  let U := S ⊓ (coordinateAnnihilator T).comap Q.mulVecLin
  have trueRad : restrictedMatrixRadical Q S = A := by
    ext x
    change x ∈ restrictedMatrixRadical Q S ↔ x ∈ (A : Set _)
    rw [rad]
    exact mem_restrictedMatrixRadical Q S x
  have size := transverseOrthogonal_finrank Q S T inf_le_left
  dsimp only at size
  rw [trueRad] at size
  change finrank k U + finrank k T ≤ _ at size
  have diff (x) (hx : x ∈ W) : x-p ∈ U := by
    obtain ⟨xh,out,lx⟩ := inside x hx
    let v := x-p
    have sv : v ∈ S := same x hx p hp
    have add : hessian F x = hessian F p + hessian F v := by
      rw [← cubicHessianMap_apply hom,show x=p+v by dsimp [v]; abel,map_add,
        cubicHessianMap_apply hom,cubicHessianMap_apply hom]
    refine ⟨sv,(mem_coordinateAnnihilator T _).mpr ?_⟩
    intro t ht
    have eq : (hessian F x) *ᵥ t = (2*(v ⬝ᵥ Q *ᵥ t)) • y := by
      rw [add,add_mulVec,show hessian F p *ᵥ t = 0 from ht.2,zero_add,
        normalGradient_hessianPair hom sym grad sv ht.1]
    have inRad : t ∈ restrictedMatrixRadical (hessian F x) H :=
      (mem_restrictedMatrixRadical _ H t).mpr ⟨incl ht.1,fun z hz ↦ by
        change z ⬝ᵥ (hessian F x) *ᵥ t = 0
        rw [eq,dotProduct_smul,smul_eq_mul,normal z hz,mul_zero]⟩
    have zero : hessian F x *ᵥ t = 0 := lowHessian_sectionRadical hom xh out lx inRad
    have van := (mul_eq_zero.mp ((smul_eq_zero.mp (eq.symm.trans zero)).resolve_right ny)).resolve_left (NeZero.ne (2:k))
    exact (dotProduct_comm _ _).trans (sym.dotProduct_mulVec_comm.trans van)
  have smaller (together : T ⊔ A = S) : U ≤ A := by
    intro v hv
    rw [← trueRad]
    refine (mem_restrictedMatrixRadical Q S _).mpr ⟨hv.1,fun z hz ↦ ?_⟩
    obtain ⟨t,ht,b,hb,rfl⟩ := Submodule.mem_sup.mp (show z ∈ T ⊔ A from together ▸ hz)
    change (t+b) ⬝ᵥ Q *ᵥ v = 0
    have zt : t ⬝ᵥ Q *ᵥ v = 0 := (dotProduct_comm _ _).trans ((mem_coordinateAnnihilator T _).mp hv.2 t ht)
    rw [add_dotProduct,zt,zero_add,sym.dotProduct_mulVec_comm]
    exact ((Set.ext_iff.mp rad b).mp hb).2 v hv.1
  have contains : A ≤ U := by
    intro a ha
    have radical : a ∈ restrictedMatrixRadical Q S := trueRad ▸ ha
    exact ⟨aS ha,(mem_coordinateAnnihilator T _).mpr (fun t ht ↦ (dotProduct_comm _ _).trans
      (((mem_restrictedMatrixRadical Q S a).mp radical).2 t ht.1))⟩
  refine ⟨U,contains,by omega,diff,?_,?_⟩
  · rintro ⟨a,ha,nz⟩
    have strict : T ⊓ A < A := lt_of_le_of_ne inf_le_right (fun eq ↦ nz
      (show a ∈ T ⊓ A by rw [eq]; exact ha).1.2)
    have less := Submodule.finrank_lt_finrank_of_lt strict
    have ranks := T.finrank_sup_add_finrank_inf_eq A
    exact smaller (Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left aS) (by omega))
  · intro zero
    have eq : T=S := inf_eq_left.mpr zero
    exact smaller (by rw [eq,sup_eq_left.mpr aS])

/-- Above a fixed normal parameter the rank-two displacements outside
the section vertex have dimension at most dim A + 1. If the Hessian
acts nontrivially on A the differences lie in A itself. -/
theorem lowHessian_normalFibre [Infinite k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (W : Set (Vec k n)) (inside : ∀ h ∈ W, h ∈ H ∧ h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2)
    (same : ∀ h ∈ W, ∀ p ∈ W, h-p ∈ S) :
    dimAtMost W (finrank k A + 1 : ℕ) ∧
      ((∀ p ∈ W, ∃ a ∈ A, hessian F p *ᵥ a ≠ 0) → dimAtMost W (finrank k A : ℕ)) := by
  rcases W.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · exact ⟨Or.inl empty,fun _ ↦ Or.inl empty⟩
  obtain ⟨U,_,size,diff,regular,_⟩ := lowHessian_normalFibre_enclosure hom flag W inside same p hp
  have bound := fibreDimension_of_sub_mem U W (fun x hx z hz ↦ by
    rw [show x-z=(x-p)-(z-p) by abel]
    exact U.sub_mem (diff x hx) (diff z hz))
  have dimension {d : ℕ} (le : finrank k U ≤ d) : dimAtMost W d := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost bound).trans (by exact_mod_cast le))
  exact ⟨dimension size,fun active ↦ dimension (Submodule.finrank_mono (regular (active p hp)))⟩

theorem coordinateQuotient_kernel (U : Submodule k (Vec k n)) :
    ∃ (m : ℕ) (L : Vec k n →ₗ[k] Vec k m), L.ker = U := by
  let b := finBasis k (Vec k n ⧸ U)
  refine ⟨_,b.equivFun.toLinearMap.comp U.mkQ,?_⟩
  ext x
  change b.equivFun (U.mkQ x) = 0 ↔ x ∈ U
  rw [b.equivFun.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero U

/-- The rank stratum uses minors of the Hessian as polynomials in the
original displacement; the section vertex can be removed constructibly. -/
theorem hessianRank_offSubspace_constructible (F : Poly k n) (U : Submodule k (Vec k n)) (r : ℕ) :
    ∃ b, complexity {h | h ∉ U ∧ (hessian F h).rank ≤ r} b := by
  classical
  let ι := (Fin (r+1) ↪ Fin n) × (Fin (r+1) ↪ Fin n)
  let minor (p : ι) := (Matrix.of fun i j ↦ pderiv (p.1 i) (pderiv (p.2 j) F)).det
  let C : Chart k n := ⟨(Finset.univ.image minor).toList,[]⟩
  have value (x : Vec k n) (p : ι) : eval x (minor p) = ((hessian F x).submatrix p.1 p.2).det :=
    (eval x).map_det _
  have eq (x : Vec k n) : x ∈ C.carrier ↔ (hessian F x).rank ≤ r := by
    rw [← Nat.not_lt, Nat.lt_iff_add_one_le,flagFrame_rank_iff_minor]
    simp only [not_exists,not_not]
    simp [C,Chart.carrier,value,ι]
  obtain ⟨m,L,ker⟩ := coordinateQuotient_kernel U
  obtain ⟨b,bound⟩ := linearKernel_constructible L
  rw [ker] at bound
  obtain ⟨_,compl⟩ := constructibleComplement_bound n b
  obtain ⟨_,bc⟩ := C.exists_bound
  have repr : {h | h ∉ U ∧ (hessian F h).rank ≤ r} = (U : Set _)ᶜ ∩ C.carrier := by
    ext h
    exact and_congr_right' (eq h).symm
  exact ⟨_,repr ▸ (compl k _ bound).inter (Chart.complexity_carrier bc)⟩

/-- Outside the vertex of the distinguished section, displacements
of Hessian rank at most two have codimension at least the transverse
rank R. In particular the whole codimension-five estimate holds at R ≥ 5. -/
theorem lowHessian_transverseCodim [IsAlgClosed k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (rank : 3 ≤ R) (span : finrank k S+3=n) :
    codimAtLeast {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2} R := by
  let Z := {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2}
  have incl := flag.2.1
  have height := flag.2.2.1
  obtain ⟨_,_,_,_,_,_,_,transverse⟩ := flag.2.2.2
  have inside (h : Vec k n) (hz : h ∈ Z) : h ∈ H := by
    by_contra off
    have cap := normalFlag_offHessian_rank hom flag h off
    have : (hessian F h).rank ≤ 2 := hz.2
    omega
  obtain ⟨m,L,ker⟩ := coordinateQuotient_kernel S
  have fibres (w : Vec k m) : dimAtMost {h ∈ Z | L h=w} (finrank k A + 1 : ℕ) := by
    refine (lowHessian_normalFibre hom flag _ ?_ ?_).1
    · rintro h ⟨hz,_⟩
      exact ⟨inside h hz,hz⟩
    · rintro h ⟨_,v⟩ p ⟨_,u⟩
      rw [← ker,LinearMap.mem_ker,map_sub,u,v,sub_self]
  have dim := linearProjection_fibre_dimension Z
    (hessianRank_offSubspace_constructible F (sectionVertexSpace F H) 2) L fibres
  have im : L '' Z ⊆ (H.map L : Set (Vec k m)) := by
    rintro _ ⟨h,hz,rfl⟩
    exact Submodule.mem_map_of_mem (inside h hz)
  have imageDim := (affineDim_mono im).trans_eq (subspace_affineDim (H.map L))
  have size := subspace_map_nullity L H
  rw [ker,inf_eq_right.mpr incl] at size
  have count : finrank k (H.map L) + (finrank k A+1) = n-R := by omega
  refine Or.inr ⟨by omega,?_⟩
  exact (dim.trans (add_le_add_left imageDim _)).trans_eq (by exact_mod_cast count)

end DimensionGrowth
