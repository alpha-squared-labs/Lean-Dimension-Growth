/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRationalFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseFrameParameters
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalIncidenceReduction
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseFixedFrameTests

/-! A bounded-norm certificate for a rational six-output chart with an
infinite geometric projective base. Boundedness of the fibre of pivot
data provides a point over the residue field itself. Its six quadrics
retain an infinite geometric base and a nonempty open of finite fibres. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private def baseLineFrameAt {R : Type} [CommRing R] {n : ℕ} (F : Poly R n)
    (A : Matrix (Fin (6+4)) (Fin n) R) (Q : Fin 6 → Poly R 4) (G : Poly R 4)
    {k : Type} [Field k] (φ : R →+* k) : Prop :=
  Function.Surjective (A.map φ).mulVecLin ∧ ∃ H : NormalForms k 4 6,
    map φ F=normalFramePolynomial (A.map φ) H.outputs H.residual ∧
    (∀ i,H.outputs i=map φ (Q i)) ∧ H.residual=map φ G ∧
    H.geometricModel.base.Infinite ∧ H.geometricModel.genericallyFinite

private theorem baseLineFrameAt_tests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n)
    (A : Matrix (Fin (6+4)) (Fin n) R) (Q : Fin 6 → Poly R 4) (G : Poly R 4)
    (hq : ∀ i,(Q i).IsHomogeneous 2) (hg : G.IsHomogeneous 3) :
    ∃ S : Finset R,∀ (k l : Type) [Field k] [Field l] (α : R →+* k) (β : R →+* l),
      (∀ a∈S,α a=0 ↔ β a=0) → baseLineFrameAt F A Q G α → baseLineFrameAt F A Q G β := by
  obtain ⟨J,rank⟩ := determinantFrame_rankTests A (6+4)
  obtain ⟨I,independent⟩ := polynomialIndependence_reductionTests Q
  obtain ⟨Z,finite⟩ := finiteProjectiveBase_reductionTests Q
  obtain ⟨O,generic⟩ := genericallyFiniteOutput_reductionTests Q
  let D := normalFramePolynomial A Q G-F
  let S := (((J∪I)∪Z)∪O)∪D.support.image D.coeff
  refine ⟨S,?_⟩
  rintro k l _ _ α β same ⟨sr,H,equation,outputs,res,inf,gen⟩
  let ι := algebraMap k (Alg k)
  let μ := algebraMap l (Alg l)
  have sameGeom (s) (hs : s∈S) : (ι.comp α) s=0 ↔ (μ.comp β) s=0 := by
    simp only [RingHom.comp_apply,map_eq_zero_iff _ ι.injective,map_eq_zero_iff _ μ.injective]
    exact same s hs
  have oldQ (i) : H.geometricModel.outputs i=map (ι.comp α) (Q i) := by
    change map ι (H.outputs i)=_
    rw [outputs,MvPolynomial.map_map]
  have ind : LinearIndependent l (fun i ↦ map β (Q i)) := by
    apply geometricOutput_descends
    have before : LinearIndependent (Alg k) (fun i ↦ map (ι.comp α) (Q i)) :=
      (funext oldQ) ▸ H.geometricModel.independent
    have after := (independent (Alg k) (Alg l) (ι.comp α) (μ.comp β)
      (fun s hs ↦ sameGeom s (by simp [S,hs]))).mp before
    have eq (i) : geometric (map β (Q i))=map (μ.comp β) (Q i) := MvPolynomial.map_map ..
    rwa [funext eq]
  let N : NormalForms l 4 6 := ⟨fun i ↦ map β (Q i),fun i ↦ (hq i).map β,ind,map β G,hg.map β⟩
  have newQ (i) : N.geometricModel.outputs i=map (μ.comp β) (Q i) := MvPolynomial.map_map ..
  have full : (A.map α).rank=6+4 := by simpa only [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp sr
  have rankN := (rank k l α β (fun s hs ↦ same s (by simp [S,hs]))).mp full
  refine ⟨Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa only [Fintype.card_fin] using rankN),
    N,?_,fun _ ↦ rfl,rfl,?_,?_⟩
  · have van : map α D=0 := by
      rw [show D=_ from rfl,map_sub,normalFramePolynomial_map,←funext outputs,←res,←equation,sub_self]
    have eq := coefficientTests D α β (fun s hs ↦ same s (by simp [S,hs])) van
    rw [show D=_ from rfl,map_sub,normalFramePolynomial_map,sub_eq_zero] at eq
    exact eq.symm
  · intro small
    exact inf (finite (Alg l) (Alg k) (μ.comp β) (ι.comp α) (fun s hs ↦ (sameGeom s (by simp [S,hs])).symm)
      N.geometricModel H.geometricModel newQ oldQ small)
  · exact generic (Alg k) (Alg l) (ι.comp α) (μ.comp β) (fun s hs ↦ sameGeom s (by simp [S,hs]))
      H.geometricModel N.geometricModel oldQ newQ gen

/-- All good residue fields retain a ground-field pivot frame and the
geometric conditions tested on that very frame. Only the coefficients of
the original cubic enter the uniform norm exponent. -/
theorem sixOutput_splitPivot_systemCertificate (K : Type) [Field K] [NumberField K] (n : ℕ)
    (system : (k : Type) → [Field k] → NormalForms k 4 6 → Prop) (tests : NormalSystemTests 4 6 system) :
    ∃ D : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ d,integralWidth (F.coeff d:K) T) → let g := map (algebraMap (𝓞 K) K) F
      ∀ (u : Fin 4 → Fin n) (v : Fin 6 → Fin n) (A : Matrix (Fin (6+4)) (Fin n) K) (N : NormalForms K 4 6),
      normalFramePivot A u v → Function.Surjective A.mulVecLin → g=normalFramePolynomial A N.outputs N.residual →
      N.geometricModel.base.Infinite →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),
        ρ z≠0 → (geoForm 3 g → geoForm 3 (map ρ F)) ∧ effective (map ρ F)=effective g ∧
          ∃ (L : Matrix (Fin (6+4)) (Fin n) l) (M : NormalForms l 4 6),normalFramePivot L u v ∧
            Function.Surjective L.mulVecLin ∧ map ρ F=normalFramePolynomial L M.outputs M.residual ∧
            M.geometricModel.base.Infinite ∧ M.geometricModel.genericallyFinite ∧
            (system (Alg K) N.geometricModel → system (Alg l) M.geometricModel) := by
  let I := AffineTerms n 3
  let p := Fintype.card I
  let e : I ≃ Fin p := Fintype.equivFin _
  let m := finiteBaseParameterCount n
  let R := Poly ℤ (p+m)
  let Y (j : Fin m) : R := X (Fin.natAdd p j)
  let P := affineFromCoefficients (fun j : AffineTerms n 3 ↦ (X (Fin.castAdd m (e j)) : R))
  let d := finiteBaseFrameDecode (n:=n) Y
  obtain ⟨hq,hg⟩ := finiteBaseFrameDecode_hom (n:=n) Y
  obtain ⟨Q,test⟩ := baseLineFrameAt_tests P d.1 d.2.1 d.2.2 hq hg
  obtain ⟨V,pivots⟩ := normalFramePivot_tests d.1
  obtain ⟨W,factors⟩ := affineIrreducibility_tests P 3 (by decide)
  obtain ⟨marks,conditions⟩ := tests R d.2.1 d.2.2
  obtain ⟨J,rank⟩ := effectiveRank_reductionTests P
  let U := (((Q∪V)∪W)∪marks)∪J
  obtain ⟨D,reduce⟩ := finiteRationalPattern_reduction K (p:=p) (m:=m) U
  refine ⟨D,?_⟩
  intro F T big hom width g u v A N pivot onto pol base
  let a : Vec (𝓞 K) p := fun j ↦ F.coeff (e.symm j).val
  let ι := algebraMap (𝓞 K) K
  let κ := algebraMap K (Alg K)
  let read {k : Type} [Field k] (t : Vec k p) (w : Vec k m) : R →+* k := eval₂Hom (Int.castRingHom k) (Fin.append t w)
  have decode {k : Type} [Field k] (t : Vec k p) (w : Vec k m) :
      (d.1.map (read t w),fun i ↦ map (read t w) (d.2.1 i),map (read t w) d.2.2)=finiteBaseFrameDecode w := by
    have tail : (read t w) ∘ Y=w := by
      funext j
      change eval₂ (Int.castRingHom k) (Fin.append t w) (X (Fin.natAdd p j))=w j
      rw [eval₂_X,Fin.append_right]
    exact (finiteBaseFrameDecode_map (read t w) Y).trans (congrArg (finiteBaseFrameDecode (n:=n)) tail)
  have equation {k : Type} [Field k] (ρ : 𝓞 K →+* k) (w : Vec k m) : map (read (ρ ∘ a) w) P=map ρ F := by
    rw [show P=_ from rfl,map_affineFromCoefficients,←affineFromCoefficients_recover F hom.totalDegree_le,map_affineFromCoefficients]
    apply congrArg (affineFromCoefficients (n:=n) (e:=3))
    funext j
    change eval₂ (Int.castRingHom k) (Fin.append (ρ ∘ a) w) (X (Fin.castAdd m (e j)))=ρ (F.coeff j.val)
    rw [eval₂_X,Fin.append_left]
    simp [a]
  have form : N.hasModel g :=
    ⟨(splitEndpointCoordinates K 6 4).toLinearMap.comp A.mulVecLin,
      (splitEndpointCoordinates K 6 4).surjective.comp onto,fun x ↦ by rw [pol,normalFramePolynomial_eval];rfl⟩
  have gen := sixQuaternary_infiniteBase_genericallyFinite N.geometricModel base
  let data : FiniteBaseFrameTriple K n := (A,N.outputs,N.residual)
  let w := finiteBaseFrameEncode data
  let φ := read (ι ∘ a) w
  have old := (decode (ι ∘ a) w).trans (finiteBaseFrameDecode_encode data N.quadratic N.cubic)
  have ma : d.1.map φ=A := congrArg Prod.fst old
  have qu : (fun i ↦ map φ (d.2.1 i))=N.outputs := congrArg (fun t : FiniteBaseFrameTriple K n ↦ t.2.1) old
  have re : map φ d.2.2=N.residual := congrArg (fun t : FiniteBaseFrameTriple K n ↦ t.2.2) old
  have oldData : baseLineFrameAt P d.1 d.2.1 d.2.2 φ :=
    ⟨ma ▸ onto,N,ma ▸ (equation ι w).trans pol,fun i ↦ (congrFun qu i).symm,re.symm,base,gen⟩
  have chart : normalFramePivot (d.1.map φ) u v := ma ▸ pivot
  let t := κ ∘ (ι ∘ a)
  have original : N.geometricModel.hasModel (map (κ.comp ι) F) := by
    have lifted := N.geometricModel_hasModel form
    change N.geometricModel.hasModel (map κ (map ι F)) at lifted
    rwa [MvPolynomial.map_map] at lifted
  have finite : {y : Vec (Alg K) m | ∀ h∈U,φ h=0 ↔ read t y h=0}.Finite := by
    apply ((sixQuaternary_infiniteBase_chartData_finite N.geometricModel original base u v).preimage
      (finiteBaseFrameDecode_injective (R:=Alg K) (n:=n)).injOn).subset
    intro y same
    let ψ := read t y
    obtain ⟨rk,M,eq,out,res,_,_⟩ := test K (Alg K) φ ψ (fun s hs ↦ same s (by simp [U,hs])) oldData
    have piv := pivots K (Alg K) φ ψ (fun s hs ↦ same s (by simp [U,hs])) u v chart
    have newData := decode t y
    have mat : d.1.map ψ=(finiteBaseFrameDecode y).1 := congrArg Prod.fst newData
    have qs : (fun i ↦ map ψ (d.2.1 i))=(finiteBaseFrameDecode y).2.1 := congrArg (fun r : FiniteBaseFrameTriple (Alg K) n ↦ r.2.1) newData
    have rs : map ψ d.2.2=(finiteBaseFrameDecode y).2.2 := congrArg (fun r : FiniteBaseFrameTriple (Alg K) n ↦ r.2.2) newData
    refine ⟨mat ▸ piv,mat ▸ rk,?_,M,fun i ↦ (out i).trans (congrFun qs i),res.trans rs⟩
    rw [←mat,←qs,←rs,←funext out,←res,←eq]
    exact (equation (κ.comp ι) y).symm
  obtain ⟨z,nz,bound,keep⟩ := reduce a w T big (fun j ↦ width _) finite
  refine ⟨z,nz,bound,?_⟩
  intro l _ ρ good
  obtain ⟨y,same⟩ := keep l ρ good
  let ψ := read (ρ ∘ a) y
  obtain ⟨sur,M,eq,out,res,pos,principal⟩ := test K l φ ψ (fun s hs ↦ same s (by simp [U,hs])) oldData
  let μ := algebraMap l (Alg l)
  have equal (s) (hs : s∈U) : (κ.comp φ) s=0 ↔ (μ.comp ψ) s=0 := by
    simp only [RingHom.comp_apply,map_eq_zero_iff _ κ.injective,map_eq_zero_iff _ μ.injective]
    exact same s hs
  have pivot' := pivots K l φ ψ (fun s hs ↦ same s (by simp [U,hs])) u v chart
  have kept := conditions (Alg K) (Alg l) (κ.comp φ) (μ.comp ψ) (fun s hs ↦ equal s (by simp [U,hs]))
    N.geometricModel M.geometricModel
    (fun i ↦ (MvPolynomial.map_map ..).symm.trans (congrArg (map κ) (congrFun qu i)))
    (fun i ↦ (MvPolynomial.map_map ..).symm.trans (congrArg (map μ) (out i).symm))
    ((MvPolynomial.map_map ..).symm.trans (congrArg (map κ) re))
    ((MvPolynomial.map_map ..).symm.trans (congrArg (map μ) res.symm))
  have ground : map (κ.comp φ) P=geometric (map ι F) := by rw [←MvPolynomial.map_map,equation ι w];rfl
  have reduced : map (μ.comp ψ) P=geometric (map ρ F) := by rw [←MvPolynomial.map_map,equation ρ y];rfl
  refine ⟨?_,?_,d.1.map ψ,M,pivot',sur,(equation ρ y).symm.trans eq,pos,principal,kept⟩
  · intro geo
    have irreducible := factors (Alg K) (Alg l) (κ.comp φ) (μ.comp ψ) (fun s hs ↦ equal s (by simp [U,hs]))
    rw [ground,reduced] at irreducible
    exact ⟨hom.map ρ,(irreducible ((geo.1.map _).totalDegree geo.2.ne_zero) geo.2).2⟩
  · have eqRank := rank (Alg K) (Alg l) (κ.comp φ) (μ.comp ψ) (fun s hs ↦ equal s (by simp [U,hs]))
    rw [ground,reduced] at eqRank
    exact (effective_baseChange (E:=Alg l) (map ρ F)).symm.trans
      (eqRank.symm.trans (effective_baseChange (E:=Alg K) g))

/-- At all prime ideals avoiding one bounded-norm element, a rational pivot
frame specializes to a rational rectangular presentation of the original
cubic with the same two geometric properties of its normal quadrics.
The exponent is uniform over the cubic, its rational plane and its vertex. -/
theorem sixQuaternary_infiniteBase_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ d,integralWidth (F.coeff d:K) T) → ∀ H : NormalForms K 4 6,
      H.hasModel (map (algebraMap (𝓞 K) K) F) → H.geometricModel.base.Infinite →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),
        ρ z≠0 → (geoForm 3 (map (algebraMap (𝓞 K) K) F) → geoForm 3 (map ρ F)) ∧
          ∃ (A : Matrix (Fin (6+4)) (Fin n) l) (M : NormalForms l 4 6),Function.Surjective A.mulVecLin ∧
          map ρ F=normalFramePolynomial A M.outputs M.residual ∧ M.geometricModel.base.Infinite ∧
          M.geometricModel.genericallyFinite := by
  have tests : NormalSystemTests 4 6 (fun _ _ _ ↦ True) := by
    intro R _ _ _
    exact ⟨∅,by intros;trivial⟩
  obtain ⟨D,certificate⟩ := sixOutput_splitPivot_systemCertificate K n _ tests
  refine ⟨D,?_⟩
  intro F T big hom width H form inf
  obtain ⟨u,v,A,N,pivot,onto,eq,base,_⟩ := sixQuaternary_infiniteBase_normalizedFrame H form inf
  obtain ⟨z,nz,sz,keep⟩ := certificate F T big hom width u v A N pivot onto eq base
  refine ⟨z,nz,sz,?_⟩
  intro l _ ρ good
  obtain ⟨geo,_,L,M,_,sur,pol,pos,gen,_⟩ := keep l ρ good
  exact ⟨geo,L,M,sur,pol,pos,gen⟩

end DimensionGrowth
