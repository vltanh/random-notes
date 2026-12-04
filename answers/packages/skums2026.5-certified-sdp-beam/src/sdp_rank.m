function sdp_rank()
% Use the public solveSDPRelaxation at the pinned SDPTree commit.
addpath(getenv('BME_BEAM_SDPTREE_CODE'));
D = readmatrix(getenv('BME_BEAM_DISTANCE_CSV'));
m = size(D,1);
K = str2double(getenv('BME_BEAM_DEPTH'));
[Y,B,~,~,~,~,out] = solveSDPRelaxation(D,K,[],[]);
assert(out.problem == 0, out.info);
pairs = nchoosek(1:m,2);
switch getenv('BME_BEAM_HEURISTIC')
    case 'profile'
        Delta = 2*Y{1} + 2*Y{2};
        for k = 2:K
            Delta = Delta + (4^k - 4^(k-1))*Y{k+1};
        end
        scores = sum(abs(Delta(pairs(:,1),:) - Delta(pairs(:,2),:)),2);
    case 'separability'
        scores = zeros(size(pairs,1),1);
        ids = sub2ind([m,m],pairs(:,1),pairs(:,2));
        for k = 1:numel(B)
            entries = B{k}(ids);
            scores = scores - double(entries == max(entries));
        end
    otherwise
        error('Unknown ranking heuristic.');
end
assert(all(isfinite(scores)));
ranked = sortrows([scores,pairs],[1 2 3]);
writematrix(ranked(:,2:3)-1,getenv('BME_BEAM_PAIRS_CSV'));
end
