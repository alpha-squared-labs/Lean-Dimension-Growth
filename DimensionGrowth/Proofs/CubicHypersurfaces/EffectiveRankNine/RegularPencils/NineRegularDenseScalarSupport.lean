/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularIsotropicFrequency
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The product of the displacement quadric and the isotropic frequency
locus is a uniform codimension-seven support in the original eighteen
coordinates for infinitely many constant regular scales in the nine-variable fourth-moment argument. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
variable {K : Type} [Field K]

/-- The six conditions on the original nine frequencies at scale zero. -/
def constantFrequencySupport (A : Mat K 6) (B : Fin 6 → Poly K 2) : Set (Vec K (6+3)) :=
  {w | (front (n:=3) w∈orthogonalFrequencySpace A B ∧ quad A (front (n:=3) w)=0) ∧ back (m:=6) w=0}

/-- The independent displacement equation in addition to the frequency
conditions at scale zero. -/
def denseScalarSupport (M : Mat K 6) (B : Fin 6 → Poly K 2) : Set (Vec K (9+9)) :=
  {z | quad M (front (n:=3) (front (n:=9) z))=0 ∧ back (m:=9) z∈constantFrequencySupport M⁻¹ B}

private theorem frequencyChart [IsAlgClosed K] [NeZero (2:K)] (A : Mat K 6) (sym : A.IsSymm)
    (invertible : IsUnit A) (B : Fin 6 → Poly K 2) (rank : 2≤finrank K (Submodule.span K (Set.range B))) :
    ∃ C : Chart K (6+3), C.carrier=constantFrequencySupport A B ∧ C.bounded 10 ∧ dimAtMost C.carrier 3 := by
  let W := orthogonalFrequencySpace A B
  obtain ⟨forms,len,hom,locus⟩ := subspace_boundedLinearEquations W
  let T : Chart K 6 := ⟨flagFrameQuadric A :: forms,[]⟩
  have spec (v : Vec K 6) : v∈T.carrier ↔ v∈W ∧ quad A v=0 := by
    have mem : v∈W ↔ ∀ f∈forms,eval v f=0 := by
      change v∈(W : Set _) ↔ _
      rw [←locus,zeroLocus_span]
      rfl
    simp [T,Chart.carrier,mem,flagFrameQuadric_eval,and_comm]
  have tb : T.bounded 7 := by
    refine ⟨by simpa [T] using (show forms.length+1≤7 by omega),?_⟩
    intro f hf
    rcases (show f=flagFrameQuadric A ∨ f∈forms by simpa [T] using hf) with rfl | hf
    · exact (flagFrameQuadric_degree A).trans (by decide)
    · exact (hom f hf).totalDegree_le.trans (by decide)
  let Z : Chart K 3 := ⟨List.ofFn (fun i : Fin 3 ↦ X i),[]⟩
  have zspec (t : Vec K 3) : t∈Z.carrier ↔ t=0 := by
    constructor
    · intro ht
      exact funext fun i ↦ (eval_X i).symm.trans (ht.1 (X i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · rintro rfl
      simp [Z,Chart.carrier]
  have zb : Z.bounded 3 := by
    refine ⟨by simp [Z],?_⟩
    intro f hf
    obtain ⟨i,rfl⟩ : ∃ i : Fin 3,X i=f := List.mem_ofFn.mp (by simpa only [Z,List.append_nil] using hf)
    simp
  refine ⟨T.product Z,Set.ext (fun w ↦ ?_),Chart.bounded_meet (Chart.bounded_pullCoordinates tb _)
    (Chart.bounded_pullCoordinates zb _),Chart.product_dimension (d:=3) (e:=0) T Z ?_ ?_⟩
  · rw [Chart.product_mem,spec,zspec]
    rfl
  · exact dimAtMost_subset (fun v hv ↦ (spec v).mp hv) (isotropicFrequency_dimension A sym invertible B rank)
  · apply dimAtMost_zero_of_finite
    exact (Set.finite_singleton (0 : Vec K 3)).subset fun v hv ↦ (zspec v).mp hv

theorem constantFrequencySupport_geometry [IsAlgClosed K] [NeZero (2:K)] (A : Mat K 6) (sym : A.IsSymm)
    (invertible : IsUnit A) (B : Fin 6 → Poly K 2) (rank : 2≤finrank K (Submodule.span K (Set.range B))) :
    complexity (constantFrequencySupport A B) 20 ∧ codimAtLeast (constantFrequencySupport A B) 6 := by
  obtain ⟨C,eq,bound,dim⟩ := frequencyChart A sym invertible B rank
  rw [←eq]
  exact ⟨Chart.complexity_carrier bound,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=3) dim⟩⟩

theorem denseScalarSupport_geometry [IsAlgClosed K] [NeZero (2:K)] (M : Mat K 6) (sym : M.IsSymm)
    (det : M.det≠0) (B : Fin 6 → Poly K 2) (rank : 2≤finrank K (Submodule.span K (Set.range B))) :
    complexity (denseScalarSupport M B) 31 ∧ codimAtLeast (denseScalarSupport M B) 7 := by
  have inv : IsUnit M⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_nonsing_inv];simpa using det.isUnit)
  obtain ⟨C,freq,bound,dim⟩ := frequencyChart M⁻¹ sym.inv inv B rank
  let Q : Poly K 9 := rename (Fin.castAdd 3) (flagFrameQuadric M)
  let H : Chart K 9 := ⟨[Q],[]⟩
  have val (h : Vec K 9) : eval h Q=quad M (front (n:=3) h) := by dsimp only [Q];rw [eval_rename,flagFrameQuadric_eval];rfl
  have qn : Q≠0 := by
    apply (rename_eq_zero_iff_of_injective _ (Fin.castAdd_injective 6 3)).not.mpr
    apply Irreducible.ne_zero (quadric_irreducible_of_effective (flagFrameQuadric_homogeneous M) ?_)
    rw [flagFrameQuadric_effective M sym,Matrix.rank_of_det_ne_zero det,Fintype.card_fin]
    decide
  have hb : H.bounded 2 := by
    have degree : Q.totalDegree≤2 := (totalDegree_rename_le ..).trans (flagFrameQuadric_degree M)
    simp [H,Chart.bounded,degree]
  have hd : dimAtMost H.carrier 8 := dimAtMost_subset (fun h hh ↦ hh.1 Q (by simp [H])) (hypersurface_dimAtMost qn)
  have eq : (H.product C).carrier=denseScalarSupport M B := by
    ext z
    rw [Chart.product_mem,freq]
    simp [denseScalarSupport,H,Chart.carrier,val,-Fin.natAdd_eq_addNat]
    rfl
  rw [←eq]
  exact ⟨Chart.complexity_carrier (Chart.bounded_meet (Chart.bounded_pullCoordinates hb _)
    (Chart.bounded_pullCoordinates bound _)),Or.inr ⟨by decide,
    affineDim_le_of_dimAtMost (d:=11) (Chart.product_dimension (d:=8) (e:=3) H C hd dim)⟩⟩

/-- Infinitely many actual constant phases at the two deleted endpoints
force membership in the same fixed support in original coordinates. -/
theorem denseConstantScales_mem [Infinite K] [NeZero (2:K)] [NeZero (3:K)] {F : Poly K (6+3)}
    (hom : F.IsHomogeneous 3) (M : Mat K 6) (sym : M.IsSymm)
    (B : Fin 6 → Poly K 2) (hb : ∀ i,(B i).IsHomogeneous 2) (c : Poly K 3) (hc : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c)
    (h w : Vec K (6+3)) (U : Set K) (inf : U.Infinite) :
    let p := back (m:=6) h 0
    let v := (2:K)⁻¹ • front (n:=3) w
    let d := (2:K)⁻¹ • front (n:=3) (gradientAt F h)
    let l := back (m:=6) w
    let g := back (m:=6) (gradientAt F h)
    (∀ u∈U,∃ σ ρ a : K, σ≠0 ∧ σ*ρ*(1-ρ)=u ∧ ∀ t : Vec K 3, momentMask ρ p t →
      σ*eval t c+dot (l+u • g) t-quad M⁻¹ (fun i ↦ σ*eval ![t 1,t 2] (B i)+(v+u • d) i)/(σ*t 0)=a) →
      Fin.append h w∈denseScalarSupport M B := by
  intro p v d l g flat
  obtain ⟨_,lz,_,shift,isotropic,orth⟩ := denseOriginalEquations hom M sym B hb c hc model h w U inf flat
  have twice : (2:K) • v=front (n:=3) w := by simp [v,smul_smul,NeZero.ne (2:K)]
  have perp := (mem_orthogonalFrequencySpace M⁻¹ B v).mpr (fun z ↦ (orth z).2)
  have q := (flagFrameQuadric_homogeneous M⁻¹).eval_smul (2:K) v
  rw [twice,flagFrameQuadric_eval,flagFrameQuadric_eval,isotropic,mul_zero] at q
  have freq : w∈constantFrequencySupport M⁻¹ B :=
    ⟨⟨twice ▸ (orthogonalFrequencySpace M⁻¹ B).smul_mem (2:K) perp,q⟩,lz⟩
  change quad M (front (n:=3) (front (n:=9) (Fin.append h w)))=0 ∧ back (m:=9) (Fin.append h w)∈_
  rw [show front (n:=9) (Fin.append h w)=h from funext (Fin.append_left h w),
    show back (m:=9) (Fin.append h w)=w from funext (Fin.append_right h w)]
  exact ⟨shift,freq⟩

end DimensionGrowth.NineRegular
