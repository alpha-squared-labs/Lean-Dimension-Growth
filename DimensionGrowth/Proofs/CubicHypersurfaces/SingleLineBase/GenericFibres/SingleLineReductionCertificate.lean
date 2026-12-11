/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.GenericFiniteOutputSpecialization
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests

/-! Specialization of the geometric normal presentation in `Claim.singleLineSmallFibers`.
The zero fibre is recognized by its dimension and closure under addition.
All output levels, including the distinguished zero level, specialize by
a single finite collection of tests on the coefficients. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private theorem outputFibreDimensionTests {R : Type} [CommRing R] {f t : ℕ}
    (Q : Fin f → Poly R t) :
    ∃ U : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈U, φ a=0 ↔ ψ a=0) →
      ∀ (M : NormalForms k t f) (N : NormalForms l t f),
      (∀ i,map φ (Q i)=M.outputs i) → (∀ i,map ψ (Q i)=N.outputs i) →
      ∀ y : Vec l f, ∃ x : Vec k f, (x=0 ↔ y=0) ∧ affineDim (M.fiber x)=affineDim (N.fiber y) := by
  let equations (i : Fin f) : Poly (Poly R f) t := map C (Q i)-C (X i)
  obtain ⟨H,compare⟩ := chartAffineDim_reductionTests 1 equations
  let coords := Finset.univ.image (X : Fin f → Poly R f)
  obtain ⟨U,realize⟩ := polynomialFrame_specialization (H∪coords)
  refine ⟨U,?_⟩
  intro k l _ _ _ _ φ ψ same M N old new y
  obtain ⟨x,pattern⟩ := realize l k ψ φ (fun a ha ↦ (same a ha).symm) y
  have fibre {E : Type} [Field E] (ρ : R →+* E) (O : NormalForms E t f)
      (hQ : ∀ i,map ρ (Q i)=O.outputs i) (z : Vec E f) :
      {a | (∀ i,eval₂ (eval₂Hom ρ z) a (equations i)=0) ∧
        eval₂ (eval₂Hom ρ z) a (1 : Poly (Poly R f) t)≠0}=O.fiber z := by
    ext a
    change ((∀ i, (eval₂Hom (eval₂Hom ρ z) a) (map C (Q i)-C (X i))=0) ∧ _) ↔ O.mapValue a=z
    have val (i) : (eval₂Hom (eval₂Hom ρ z) a) (map C (Q i))=O.mapValue a i := by
      change eval₂ (eval₂Hom ρ z) a (map C (Q i))=eval a (O.outputs i)
      rw [eval₂_map,←hQ,eval_map,eval₂Hom_comp_C]
    simp only [eval₂_one,map_sub,val,eval₂Hom_C,eval₂Hom_X',
      sub_eq_zero,_root_.funext_iff]
    exact and_iff_left (one_ne_zero (α:=E))
  refine ⟨x,?_,?_⟩
  · rw [funext_iff,funext_iff]
    apply forall_congr'
    intro i
    simpa using (pattern (X i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
  · rw [←fibre φ M old,←fibre ψ N new]
    exact compare k l (eval₂Hom φ x) (eval₂Hom ψ y)
      (fun a ha ↦ (pattern a (Finset.mem_union_left _ ha)).symm)

private theorem zeroFibreAdditionTests {R : Type} [CommRing R] {f : ℕ} (Q : Fin f → Poly R 4) :
    ∃ U : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈U,φ a=0 ↔ ψ a=0) →
      ∀ (M : NormalForms k 4 f) (N : NormalForms l 4 f),
      (∀ i,map φ (Q i)=M.outputs i) → (∀ i,map ψ (Q i)=N.outputs i) →
      singleLine M.base → ∀ x∈N.fiber 0,∀ y∈N.fiber 0,x+y∈N.fiber 0 := by
  let left (i : Fin 4) : Poly R (4+4) := X (i.castAdd 4)
  let right (i : Fin 4) : Poly R (4+4) := X (i.natAdd 4)
  let tests (v : Fin 4 → Poly R (4+4)) := Finset.univ.image (fun i ↦ eval₂ C v (Q i))
  let S := (tests left∪tests right)∪tests (left+right)
  obtain ⟨U,realize⟩ := polynomialFrame_specialization S
  refine ⟨U,?_⟩
  intro k l _ _ _ _ φ ψ same M N old new line x hx y hy
  obtain ⟨V,_,base⟩ := normalForms_singleLine_zeroFiber M line
  obtain ⟨z,pattern⟩ := realize l k ψ φ (fun a ha ↦ (same a ha).symm) (Fin.append x y)
  let a : Vec k 4 := front z
  let b : Vec k 4 := back z
  have level (v : Fin 4 → Poly R (4+4)) (inc : tests v⊆S)
      (u : Vec k 4) (w : Vec l 4) (src : ∀ i,(eval₂Hom φ z) (v i)=u i)
      (dst : ∀ i,(eval₂Hom ψ (Fin.append x y)) (v i)=w i) :
      u∈M.fiber 0 ↔ w∈N.fiber 0 := by
    change M.mapValue u=0 ↔ N.mapValue w=0
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro i
    have h := (pattern _ (inc (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).symm
    change (eval₂Hom φ z) (eval₂ C v (Q i))=0 ↔ (eval₂Hom ψ (Fin.append x y)) (eval₂ C v (Q i))=0 at h
    rw [eval₂_comp_left,eval₂_comp_left,eval₂Hom_comp_C,eval₂Hom_comp_C,
      show (eval₂Hom φ z) ∘ v=u from funext src,show (eval₂Hom ψ (Fin.append x y)) ∘ v=w from funext dst] at h
    change eval u (M.outputs i)=0 ↔ eval w (N.outputs i)=0
    rwa [←old,←new,eval_map,eval_map]
  have ha := (level left (fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)) a x
    (fun i ↦ eval₂_X ..) (fun i ↦ by simp [left])).mpr hx
  have hb := (level right (fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h)) b y
    (fun i ↦ eval₂_X ..) (fun i ↦ by simp [right,-Fin.natAdd_eq_addNat])).mpr hy
  apply (level (left+right) (fun _ h ↦ Finset.mem_union_right _ h) (a+b) (x+y)
    (fun i ↦ by simp [a,b,front,back,left,right]) (fun i ↦ by simp [left,right,-Fin.natAdd_eq_addNat])).mp
  rw [base] at ha hb ⊢
  exact V.add_mem ha hb

/-- A single base line and a prescribed bound on every nonzero geometric
output fibre. Level zero includes finite fibres, level one is the `Claim.singleLineSmallFibers` model. -/
abbrev singleLineBoundedFibreModel {k : Type} [Field k] {n : ℕ} (f d : ℕ) (F : Poly k n) : Prop :=
  geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤d)

theorem singleLineBoundedFibreModel_mono {k : Type} [Field k] {n f d j : ℕ} {F : Poly k n}
    (h : singleLineBoundedFibreModel f d F) (le : d≤j) : singleLineBoundedFibreModel f j F := by
  obtain ⟨M,model,line,gen,small⟩ := h
  exact ⟨M,model,line,gen,fun y ny ↦ (small y ny).trans (by exact_mod_cast le)⟩

/-- The single line, the finite general fibre and every nonzero small
fibre survive simultaneously in the geometric presentation. -/
theorem singleLine_boundedOutputTests (f d : ℕ) : NormalOutputTests 4 f
    (fun _ _ M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0, affineDim (M.fiber y)≤d) := by
  intro R _ Q
  obtain ⟨U,dimensions⟩ := outputFibreDimensionTests Q
  obtain ⟨V,addition⟩ := zeroFibreAdditionTests Q
  obtain ⟨W,generic⟩ := genericallyFiniteOutput_reductionTests Q
  refine ⟨(U∪V)∪W,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new ⟨line,gen,small⟩
  have dims := dimensions k l φ ψ (fun _ ha ↦ same _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))) M N old new
  have add := addition k l φ ψ (fun _ ha ↦ same _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha))) M N old new line
  refine ⟨?_,generic k l φ ψ (fun _ ha ↦ same _ (Finset.mem_union_right _ ha)) M N
    (fun i ↦ (old i).symm) (fun i ↦ (new i).symm) gen,?_⟩
  · let S : Submodule l (Vec l 4) :=
      { carrier := N.fiber 0
        zero_mem' := by
          funext i
          change eval 0 (N.outputs i)=0
          rw [eval_zero]
          exact (N.quadratic i).coeff_eq_zero (d:=0) (by simp)
        add_mem' := fun {x y} hx hy ↦ add x hx y hy
        smul_mem' := by
          intro c x hx
          funext i
          change eval (c • x) (N.outputs i)=0
          rw [(N.quadratic i).eval_smul,show eval x (N.outputs i)=0 from congrFun hx i,mul_zero] }
    obtain ⟨A,rank,base⟩ := normalForms_singleLine_zeroFiber M line
    obtain ⟨x,hx,eq⟩ := dims 0
    rw [hx.mpr rfl,base,subspace_affineDim,rank,show N.fiber 0=(S : Set _) from rfl,subspace_affineDim] at eq
    exact ⟨S,by exact_mod_cast eq.symm,rfl⟩
  · intro y ny
    obtain ⟨x,hx,eq⟩ := dims y
    exact eq.ge.trans (small x (ny ∘ hx.mp))

theorem singleLine_finiteOutputTests (f : ℕ) : NormalOutputTests 4 f
    (fun _ _ M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0, affineDim (M.fiber y)≤1) :=
  singleLine_boundedOutputTests f 1

/-- A single bounded-norm element in the original ring of integers
preserves `Claim.singleLineSmallFibers` over every residue field avoiding it, for arbitrary vertices.
The frame and base line are allowed to be defined over the algebraic closure. -/
theorem singleLine_boundedFibreCertificate (K : Type) [Field K] [NumberField K] (n f d : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → geomNormal g 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
        ∀ y≠0,affineDim (M.fiber y)≤d) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),
        ρ z≠0 → let G := map ρ F
        geoForm 3 G ∧ effective G=effective g ∧ geomNormal G 4 f (fun M ↦
          singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤d) := by
  obtain ⟨D,cert⟩ := normalPresentation_outputCertificate K n 4 f _ (singleLine_boundedOutputTests f d)
  refine ⟨D,?_⟩
  rintro F T big hom width g geo ⟨M,model,line⟩
  obtain ⟨z,nz,sz,keep⟩ := cert F T big hom width geo M model
  refine ⟨z,nz,sz,?_⟩
  intro l _ ρ good
  obtain ⟨integral,eff,N,present,_,transfer⟩ := keep l ρ good
  exact ⟨integral,eff,N,present,transfer line⟩

theorem singleLine_reductionCertificate (K : Type) [Field K] [NumberField K] (n f : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → geomNormal g 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
        ∀ y≠0,affineDim (M.fiber y)≤1) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),
        ρ z≠0 → let G := map ρ F
        geoForm 3 G ∧ effective G=effective g ∧ geomNormal G 4 f (fun M ↦
          singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) :=
  singleLine_boundedFibreCertificate K n f 1

end DimensionGrowth
