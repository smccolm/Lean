import GaussianModel.Foundations.PlanarCrossing.ApproximateSpans
import GaussianModel.Foundations.PlanarCrossing.Compression.Diagonal
import GaussianModel.Foundations.PlanarCrossing.Trees.Main
import GaussianModel.Foundations.PlanarCrossing.PlanarityCertificate.Main
import GaussianModel.Foundations.PlanarCrossing.Division.Main
import GaussianModel.Foundations.PlanarCrossing.Cut.Main
import GaussianModel.Foundations.PlanarCrossing.Drawing.Main
import GaussianModel.Foundations.PlanarCrossing.Circuit.Main
import GaussianModel.Foundations.PlanarCrossing.SortingNetworks.Main
import GaussianModel.Foundations.PlanarCrossing.Packing.Main
import GaussianModel.Foundations.PlanarCrossing.Surface.Main
import GaussianModel.Foundations.PlanarCrossing.UniversalSystem.Main
import GaussianModel.Foundations.PlanarCrossing.RibbonCutting.Main

namespace GaussianFoundations.Seed

theorem claim : Claim :=
  Round.claim_of
    (Round.roundClaim treesClaim (Cut.cutClaim labelledPlaneGraphStatement_holds Division.divisionClaim Draw.contract) Draw.draw)
    (Circ.machineClaim Draw.draw) sortClaim packClaim universalClaim (Narrow.narrow surfaceClaim Division.piecesClaim)

end GaussianFoundations.Seed
