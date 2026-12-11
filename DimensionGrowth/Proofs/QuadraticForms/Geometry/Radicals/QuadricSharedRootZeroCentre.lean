/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootEndpointMask
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankTwoHyperplaneCentre
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootMarkedTwist
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! The descended span itself is the zero barycentre locus in the original
two-scalar transform of the nonsplit shared-root flag. -/
public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
open MovingRadical RegularRadical

theorem quadricSharedRoot_hyperplaneAndZero_original (m : ℕ) (seven : 7≤m) : ∃ A B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
    3≤Fintype.card k → ∀ {F : Poly k (m+2)},F.IsHomogeneous 3 → effective F=m+2 →
    ∀ {H : Submodule k (Vec k (m+2))} {D E S T : Submodule (Alg k) (Vec (Alg k) (m+2))} {R : ℕ},
    normalFlag (geometric F) D S (baseSpace H) R → finrank (Alg k) S+3=m+2 →
    sharedRootTensorFlag (geometric F) E S T (baseSpace H) → (∀ v∈T,eval v (geometric F)=0) →
    (¬∃ U : Submodule k (Vec k (m+2)),baseSpace U=S) → (5≤R ∨ 8≤m) →
    ∃ V : Submodule k (Vec k (m+2)),baseSpace V=T ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ x+(r/(b+r)) • h∈V) (front z) (back z)) A B ∧
    fitsFifth (n:=m+2) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ x+(r/(b+r)) • h∈H) (front z) (back z)) (A+2) B := by
  classical
  obtain ⟨A,b,table⟩ := pencilZeroCentre_rankOrActive m seven
  obtain ⟨A₁,b₁,rankTwo⟩ := pencilZeroCentre_rankTwo (max m 8) (le_max_right ..)
  obtain ⟨B,lift⟩ := fitsFifth_scalarPiece_surjectivePullback (m+2) (m+2) (max b b₁)
  obtain ⟨j,marked⟩ := pencilRankTwo_markedRay m seven
  obtain ⟨B₁,liftH⟩ := fitsFifth_scalarPiece_surjectivePullback (m+2) (m+2) (max b b₁+j)
  refine ⟨max A A₁,max B B₁,?_⟩
  intro k _ _ _ _ _ _ card F hom full H D E S T R flag width tensor zero nonsplit large
  obtain ⟨D₀,V,L,N,J,P,desc,ran,frame,mask,model,_,ker,two,_,ranks,inj,_,S',ds,_⟩ :=
    quadricSharedRoot_groundPencil_withFlagData hom flag width tensor zero nonsplit (m:=m) rfl
  have common : baseSpace (P.M₁.mulVecLin.ker.map L)≤S := by
    have sub : P.M₁.mulVecLin.ker.map L≤D₀ := by rw [ker,Submodule.map_comap_eq];exact inf_le_right
    exact (Submodule.span_mono (Set.image_mono sub) : baseSpace (P.M₁.mulVecLin.ker.map L)≤baseSpace D₀).trans (show baseSpace D₀≤S by rw [ds];exact inf_le_left)
  have active := quadricSharedRoot_markedTwist hom width tensor rfl L N J P inj frame mask model two common
  obtain ⟨O,opens,radial,off⟩ := quadricSharedRoot_endpointNormalMask hom full flag width tensor zero nonsplit desc
    L N J ran frame mask
  let e := splitEndpointCoordinates k m 2
  let K := J.symm.trans e.symm
  let G := linearPullback K.symm.toLinearMap F
  have eq : F=linearPullback K.toLinearMap G := frame_inverse_pullback K F
  have eff : effective G=m+2 := le_antisymm (effective_le_variables G)
    (full.symm.le.trans (eq ▸ effective_pullback_le_effective K.toLinearMap G))
  have kg (x t) : K.symm (Fin.append x t)=J (x,t) := by
    change J (e (e.symm (x,t)))=_
    rw [LinearEquiv.apply_symm_apply]
  have std (x t) : eval (Fin.append x t) G=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C := by
    rw [show G=_ from rfl,eval_linearPullback,show K.symm.toLinearMap (Fin.append x t)=J (x,t) from kg x t,model]
  have normal (x : Vec k (m+2)) : back (m:=m) (n:=2) (K x)=(J.symm x).2 := funext fun i ↦ Fin.append_right _ _ i
  have vtest (x : Vec k (m+2)) : x∈V ↔ back (m:=m) (n:=2) (K x)=0 := by
    rw [normal]
    constructor
    · intro hx
      obtain ⟨a,ha⟩ : x∈L.range := ran.symm ▸ hx
      have same : J (a,0)=x := by rw [frame,map_zero,add_zero,ha]
      exact (congrArg Prod.snd ((J.eq_symm_apply).mpr same).symm)
    · intro hx
      have rep : x=L (J.symm x).1 := by
        calc x = J ((J.symm x).1,(J.symm x).2) := (J.apply_symm_apply x).symm
             _ = _ := by rw [frame,hx,map_zero,add_zero]
      exact ran ▸ rep ▸ L.mem_range_self _
  let Q := {y : Vec k (m+2) | back (m:=m) (n:=2) y∈O}
  have htest (x : Vec k (m+2)) : x∈H ↔ back (m:=m) (n:=2) (K x) 0=0 := by
    rw [normal]
    simpa only [Prod.mk.eta,LinearEquiv.apply_symm_apply] using mask (J.symm x).1 (J.symm x).2
  let axis (h x : Vec k (m+2)) (b r : k) := b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h) 0=0
  let keep (h x : Vec k (m+2)) (b r : k) := b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0
  have maskEq : {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}=K.toLinearMap ⁻¹' Q := by
    ext x
    change geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x ↔ back (m:=m) (n:=2) (K x)∈O
    rw [normal,←opens (J.symm x).1 (J.symm x).2,Prod.mk.eta,LinearEquiv.apply_symm_apply]
  have keepEq : (fun h x (b r : k) ↦ b*r*(b+r)≠0 ∧ x+(r/(b+r)) • h∈V)=
      (fun h x ↦ keep (K.toLinearMap h) (K.toLinearMap x)) := by
    funext h x b r
    rw [vtest]
    simp only [keep,map_add,map_smul,LinearEquiv.coe_toLinearMap]
  have axisEq : (fun h x (b r : k) ↦ b*r*(b+r)≠0 ∧ x+(r/(b+r)) • h∈H)=
      (fun h x ↦ axis (K.toLinearMap h) (K.toLinearMap x)) := by
    funext h x b r
    rw [htest]
    simp only [axis,map_add,map_smul,LinearEquiv.coe_toLinearMap]
  refine ⟨V,desc,?_⟩
  intro ψ nt
  have cub := homogeneous_linearPullback K.symm.toLinearMap hom
  have rows : fitsFifth (n:=m+2) (fun z ↦ zeroOn ψ G (·∈O) (front z) (back z)) ((max A A₁ : ℕ) : ℝ) (max b b₁) := by
    rcases large with high | wide
    · have old := table k card P G cub std (·∈O) radial
        (fun p hp ↦ Or.inl (high.trans (ranks p (off p hp)).1)) ψ nt
      exact (old.enlarge (le_max_left ..)).monoConstant (by exact_mod_cast le_max_left A A₁)
    · rw [max_eq_left wide] at rankTwo
      have new := rankTwo k card P G cub eff std two.le (·∈O) radial off ψ nt
      exact (new.enlarge (le_max_right ..)).monoConstant (by exact_mod_cast le_max_right A A₁)
  have raised := lift k K.toLinearMap K.surjective ψ nt G Q ∅ keep ((max A A₁ : ℕ) : ℝ) (Nat.cast_nonneg _)
    (by simpa [zeroOn,Q,keep] using rows)
  have rayRows := marked k card P G cub eff std two active (·∈O) radial off ψ nt
  have both := fitsFifth_add (Nat.cast_nonneg (max A A₁)) (by norm_num : (0:ℝ)≤2) rows rayRows
  have axisRows : fitsFifth (n:=m+2) (fun z ↦ scalarPiece ψ G Q axis (front z) (back z)) (↑(max A A₁ : ℕ)+2) (max b b₁+j) := by
    convert both using 1
    funext z
    exact pencil_hyperplaneCentre_split ψ G (·∈O) (front z) (back z)
  have raisedH := liftH k K.toLinearMap K.surjective ψ nt G Q ∅ axis (((max A A₁ : ℕ) : ℝ)+2)
    (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (by simpa only [Set.mem_empty_iff_false,ite_false] using axisRows)
  constructor
  · rw [maskEq,keepEq]
    apply (raised.enlarge (le_max_left ..)).of_norm_le
    intro z
    rw [←eq]
    by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone]
  · rw [maskEq,axisEq]
    apply (raisedH.enlarge (le_max_right ..)).of_norm_le
    intro z
    rw [←eq]
    by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone]

theorem quadricSharedRoot_zeroCentre_original (m : ℕ) (seven : 7≤m) : ∃ A B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
    3≤Fintype.card k → ∀ {F : Poly k (m+2)},F.IsHomogeneous 3 → effective F=m+2 →
    ∀ {H : Submodule k (Vec k (m+2))} {D E S T : Submodule (Alg k) (Vec (Alg k) (m+2))} {R : ℕ},
    normalFlag (geometric F) D S (baseSpace H) R → finrank (Alg k) S+3=m+2 →
    sharedRootTensorFlag (geometric F) E S T (baseSpace H) → (∀ v∈T,eval v (geometric F)=0) →
    (¬∃ U : Submodule k (Vec k (m+2)),baseSpace U=S) → (5≤R ∨ 8≤m) →
    ∃ V : Submodule k (Vec k (m+2)),baseSpace V=T ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ x+(r/(b+r)) • h∈V) (front z) (back z)) A B := by
  obtain ⟨A,B,all⟩ := quadricSharedRoot_hyperplaneAndZero_original m seven
  refine ⟨A,B,?_⟩
  intro k _ _ _ _ _ _ card F hom eff H D E S T R flag width tensor zero nonsplit large
  obtain ⟨V,desc,rows⟩ := all k card hom eff flag width tensor zero nonsplit large
  exact ⟨V,desc,fun ψ nt ↦ (rows ψ nt).1⟩

end DimensionGrowth
