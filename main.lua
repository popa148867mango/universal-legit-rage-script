local Players = game:GetService("Players")
local RunService = game:GetService("RunService")
local UserInputService = game:GetService("UserInputService")
local VirtualInputManager = game:GetService("VirtualInputManager")
local HttpService = game:GetService("HttpService")

local player = Players.LocalPlayer
local camera = workspace.CurrentCamera
local mouse = player:GetMouse()

local CONFIG = {
	-- Rage (Независимые модули)
	FlickAimEnabled = false,
	SpinEnabled = false,
	FakeLookDown = false,
	ThirdPersonEnabled = false,

	TargetPlayers = true,
	TargetNPCs = true,
	MaxRange = math.huge,
	MinTargetDist = 0,
	HeadOffsetY = 0,
	FallbackHeightOffset = 2.2,
	RayOriginHeight = 2.0,
	LineOfSightCheck = true,

	-- Camera & Spin
	CameraZoom = 9,
	DefaultMinZoom = 0.5,
	DefaultMaxZoom = 128,
	CameraPassThroughWalls = true,
	FlickCamHeight = 2.4,
	FlickCamBackDist = 6.5,
	LockMouseCenter = true,
	SpinSpeed = 50,
	SpinPreserveVelocity = true,
	CustomFovEnabled = false,
	CustomFov = 85,

	-- Flick & Click
	ClickCooldown = 0.25,
	ClickHoldDuration = 0.025,
	FlickReturnDelay = 0.25,
	FlickCooldownPerTarget = 1.0,
	FakeDownAngleDeg = 75,

	-- Rage Movement (Speed & Bhop)
	SpeedEnabled = false,
	SpeedValue = 32,
	SpeedMethod = "WalkSpeed",

	BhopEnabled = false,
	BhopMinSpeed = 18,
	BhopMaxSpeed = 65,
	BhopIncrement = 3.5,
	BhopAutoJump = true,
	BhopResetOnStop = true,

	-- Legit (Triggerbot)
	TriggerEnabled = false,
	TriggerDelay = 0.05,
	TriggerCooldown = 0.20,
	TriggerPlayers = true,
	TriggerNPCs = true,
	TriggerHeadOnly = false,
	TriggerWallCheck = true,

	-- Legit (Aim Assist)
	LegitAimEnabled = false,
	LegitAimPlayers = true,
	LegitAimNPCs = true,
	LegitAimWallCheck = true,
	LegitAimFov = 120,
	LegitAimSmooth = 0.18,
	LegitMultipointScale = 0.65,
	LegitPointHoldMs = 120,
	LegitJitterStrength = 0.12,
	LegitJitterSpeed = 28,
	LegitAimRequireHold = true,

	-- Visuals & ESP
	EspEnabled = true,
	EspShowPlayers = true,
	EspShowNpc = true,
	EspChams = true,
	EspBoxes = true,
	EspHealthBar = true,
	EspTracers = true,
	EspHeadDot = true,
	EspNames = true,
	EspTracerOrigin = "Bottom",
	EspFillTransparency = 0.65,
	EspOutlineTransparency = 0,
	EspTextSize = 13,
	EspStudsOffsetY = 3.3,
	EspNpcColor = Color3.fromRGB(90, 185, 255),
	EspBoxColor = Color3.fromRGB(255, 255, 255),
	EspTracerColor = Color3.fromRGB(255, 120, 90),

	-- Aim Detector
	AimAnalysisEnabled = true,
	AnalysisMaxDist = math.huge,
	SnapAngleDeg = 10,
	LockFovDeg = 5.5,
	LockTimeThreshold = 0.3,
	HighTurnSpeedDegPerSec = 900,
	HighTurnMinAngleDeg = 35,
	SuspiciousThreshold = 30,
	CheatThreshold = 65,

	-- Health & Checks
	MinAliveHealth = 1,
	IgnoreForceField = true,
	DeadFlags = {
		"Dead", "IsDead", "Downed", "Knocked", "Ragdoll", "Ragdolled", "Eliminated"
	},
	NpcScanInterval = 0.5,
	EspUpdateInterval = 0.05,
}

local FAKE_DOWN_ANGLE_RAD = math.rad(CONFIG.FakeDownAngleDeg)
local HAS_DRAWING = (type(Drawing) == "table" or type(Drawing) == "userdata") and type(Drawing.new) == "function"
local DEFAULT_WALK_SPEED = 16

local spinAngle = 0
local lastClick = 0
local cameraConfigured = false

local isFlicking = false
local flickEndTime = 0
local activeFlickTarget = nil
local lockedTarget = nil
local savedRootYawCFrame = nil
local flickCooldowns = {}

local triggerHoverStart = 0
local lastTriggerTarget = nil

local legitCurrentTarget = nil
local legitCurrentPointOffset = Vector3.zero
local legitCurrentPartName = "UpperTorso"
local legitNextSwitchTime = 0

local currentBhopSpeed = CONFIG.BhopMinSpeed
local wasGroundedLastFrame = true
local speedWasActive = false

local lastCleanupTime = 0
local lastNpcScanTime = 0
local lastEspUpdateTime = 0
local cachedNpcModels = {}

local behaviorData = {}
local espObjects = {}
local drawingObjects = {}

local sharedRayParams = RaycastParams.new()
sharedRayParams.FilterType = Enum.RaycastFilterType.Exclude

local BODY_PARTS_POOL = {
	"Head",
	"UpperTorso", "Torso",
	"LowerTorso",
	"LeftUpperArm", "RightUpperArm", "Left Arm", "Right Arm",
	"LeftUpperLeg", "RightUpperLeg", "Left Leg", "Right Leg",
	"HumanoidRootPart"
}

local function hasDeadFlag(instance)
	if not instance then return false end
	for _, flag in ipairs(CONFIG.DeadFlags) do
		if instance:GetAttribute(flag) == true then
			return true
		end
		local valObj = instance:FindFirstChild(flag)
		if valObj and valObj:IsA("BoolValue") and valObj.Value == true then
			return true
		end
	end
	return false
end

local function isAliveHumanoid(hum)
	if not hum or not hum:IsA("Humanoid") then return false end
	if hum.Health < CONFIG.MinAliveHealth then return false end
	if hum.PlatformStand then return false end
	local state = hum:GetState()
	return state ~= Enum.HumanoidStateType.Dead and state ~= Enum.HumanoidStateType.Physics
end

local function isAliveCharacter(char)
	if not char or not char:IsA("Model") or not char.Parent then return false end
	if CONFIG.IgnoreForceField and char:FindFirstChildOfClass("ForceField") then return false end
	if hasDeadFlag(char) then return false end

	local plr = Players:GetPlayerFromCharacter(char)
	if plr and hasDeadFlag(plr) then return false end

	local hum = char:FindFirstChildOfClass("Humanoid")
	if not isAliveHumanoid(hum) or hasDeadFlag(hum) then return false end

	local root = char:FindFirstChild("HumanoidRootPart")
	local head = char:FindFirstChild("Head")
	if not (root and root:IsA("BasePart")) or not (head and head:IsA("BasePart")) then
		return false
	end

	return true
end

local function getRootAndHumanoid(char)
	if not char or not char.Parent then return nil, nil end
	local root = char:FindFirstChild("HumanoidRootPart")
	local hum = char:FindFirstChildOfClass("Humanoid")
	if not (root and root:IsA("BasePart")) or not isAliveHumanoid(hum) then
		return nil, nil
	end
	return root, hum
end

local function getAimPoint(char, root)
	local head = char and char:FindFirstChild("Head")
	if head and head:IsA("BasePart") then
		return head.Position + Vector3.new(0, CONFIG.HeadOffsetY, 0)
	end
	return root.Position + Vector3.new(0, CONFIG.FallbackHeightOffset + CONFIG.HeadOffsetY, 0)
end

local function hasLineOfSight(fromPos, toPos, targetCharacter)
	if not CONFIG.LineOfSightCheck then return true end
	sharedRayParams.FilterDescendantsInstances = player.Character and { player.Character } or {}
	local result = workspace:Raycast(fromPos, toPos - fromPos, sharedRayParams)
	if not result then return true end
	return result.Instance:FindFirstAncestorOfClass("Model") == targetCharacter
end

local function isValidTargetModel(model, allowPlayers, allowNPCs)
	if not isAliveCharacter(model) then return false end
	if player.Character and (model == player.Character or model:IsDescendantOf(player.Character)) then
		return false
	end
	local isPlayerChar = Players:GetPlayerFromCharacter(model) ~= nil
	if isPlayerChar and not allowPlayers then return false end
	if not isPlayerChar and not allowNPCs then return false end
	return true
end

local function getTargetPriority(charModel)
	local plr = Players:GetPlayerFromCharacter(charModel)
	if not plr then return 1, 0 end
	local data = behaviorData[plr]
	local score = data and data.suspiciousScore or 0
	if score >= CONFIG.CheatThreshold then return 3, score end
	if score >= CONFIG.SuspiciousThreshold then return 2, score end
	return 1, score
end

local function refreshNpcCache(now)
	if now - lastNpcScanTime < CONFIG.NpcScanInterval then return end
	lastNpcScanTime = now
	table.clear(cachedNpcModels)

	local seen = {}
	for _, plr in ipairs(Players:GetPlayers()) do
		if plr.Character then
			seen[plr.Character] = true
		end
	end

	for _, obj in ipairs(workspace:GetDescendants()) do
		if obj:IsA("Humanoid") and isAliveHumanoid(obj) then
			local model = obj.Parent
			if model and model:IsA("Model") and not seen[model] and isAliveCharacter(model) then
				seen[model] = true
				table.insert(cachedNpcModels, model)
			end
		end
	end
end

local function getAllLiveCharacters(now)
	refreshNpcCache(now)
	local list = {}
	local seen = {}

	for _, plr in ipairs(Players:GetPlayers()) do
		local char = plr.Character
		if char and not seen[char] and isAliveCharacter(char) then
			seen[char] = true
			table.insert(list, char)
		end
	end

	for _, npc in ipairs(cachedNpcModels) do
		if not seen[npc] and isAliveCharacter(npc) then
			seen[npc] = true
			table.insert(list, npc)
		end
	end

	return list
end

local function getBestTarget(myRoot, allChars, now)
	if lockedTarget and not isValidTargetModel(lockedTarget, CONFIG.TargetPlayers, CONFIG.TargetNPCs) then
		lockedTarget = nil
	end

	local bestModel, bestRoot = nil, nil
	local bestPriority, bestScore = -1, -1
	local bestDist = CONFIG.MaxRange
	local highestAvailablePriority = 0

	for _, charModel in ipairs(allChars) do
		if isValidTargetModel(charModel, CONFIG.TargetPlayers, CONFIG.TargetNPCs) then
			local p = getTargetPriority(charModel)
			if p > highestAvailablePriority then
				highestAvailablePriority = p
			end
		end
	end

	if lockedTarget and isValidTargetModel(lockedTarget, CONFIG.TargetPlayers, CONFIG.TargetNPCs) then
		local lockedPrio = getTargetPriority(lockedTarget)
		if lockedPrio >= highestAvailablePriority then
			local cdUntil = flickCooldowns[lockedTarget]
			if not cdUntil or now >= cdUntil then
				local tRoot = lockedTarget:FindFirstChild("HumanoidRootPart")
				if tRoot then
					local fromPos = myRoot.Position + Vector3.new(0, CONFIG.RayOriginHeight, 0)
					local toPos = getAimPoint(lockedTarget, tRoot)
					if hasLineOfSight(fromPos, toPos, lockedTarget) then
						return lockedTarget, tRoot
					end
				end
			else
				return nil, nil
			end
		end
	end

	for _, charModel in ipairs(allChars) do
		if isValidTargetModel(charModel, CONFIG.TargetPlayers, CONFIG.TargetNPCs) then
			local cdUntil = flickCooldowns[charModel]
			if not cdUntil or now >= cdUntil then
				local tRoot, tHum = getRootAndHumanoid(charModel)
				if tRoot and tHum then
					local dist = (tRoot.Position - myRoot.Position).Magnitude
					if dist >= CONFIG.MinTargetDist and dist <= CONFIG.MaxRange then
						local fromPos = myRoot.Position + Vector3.new(0, CONFIG.RayOriginHeight, 0)
						local toPos = getAimPoint(charModel, tRoot)
						if hasLineOfSight(fromPos, toPos, charModel) then
							local prio, score = getTargetPriority(charModel)
							local isBetter = false
							if prio > bestPriority then
								isBetter = true
							elseif prio == bestPriority then
								if prio > 1 and score ~= bestScore then
									isBetter = score > bestScore
								else
									isBetter = dist < bestDist
								end
							end
							if isBetter then
								bestPriority = prio
								bestScore = score
								bestDist = dist
								bestModel = charModel
								bestRoot = tRoot
							end
						end
					end
				end
			end
		end
	end

	if bestModel and bestPriority >= 2 then
		lockedTarget = bestModel
	end

	return bestModel, bestRoot
end

local function applyFakeLookDown(char)
	if not CONFIG.FakeLookDown or not char then return end
	local head = char:FindFirstChild("Head")
	local neck = head and head:FindFirstChild("Neck")
	if neck and neck:IsA("Motor6D") then
		neck.Transform = neck.Transform * CFrame.Angles(-FAKE_DOWN_ANGLE_RAD, 0, 0)
	end
end

local function updatePlayerAimAnalysis(plr, dt, allChars)
	if not CONFIG.AimAnalysisEnabled or plr == player then return nil end

	local char = plr.Character
	local root, hum = getRootAndHumanoid(char)
	if not root or not hum then
		behaviorData[plr] = nil
		return nil
	end

	local data = behaviorData[plr]
	if not data then
		data = {
			lastLook = root.CFrame.LookVector,
			snapCount = 0,
			lockTime = 0,
			suspiciousScore = 0,
			status = "Чист"
		}
		behaviorData[plr] = data
	end

	local head = char:FindFirstChild("Head")
	local lookVec = (head and head:IsA("BasePart")) and head.CFrame.LookVector or root.CFrame.LookVector
	local originPos = (head and head:IsA("BasePart")) and head.Position or root.Position

	local dot = math.clamp(data.lastLook:Dot(lookVec), -1, 1)
	local angleDeg = math.deg(math.acos(dot))
	data.lastLook = lookVec

	local lockedOnSomeone = false
	for _, otherChar in ipairs(allChars) do
		if otherChar ~= char then
			local oRoot = otherChar:FindFirstChild("HumanoidRootPart")
			if oRoot then
				local targetPoint = getAimPoint(otherChar, oRoot)
				local toTarget = targetPoint - originPos
				local dist = toTarget.Magnitude
				if dist > 1 and dist < CONFIG.AnalysisMaxDist then
					local aimAngle = math.deg(math.acos(math.clamp(lookVec:Dot(toTarget.Unit), -1, 1)))
					if aimAngle <= CONFIG.LockFovDeg then
						lockedOnSomeone = true
						break
					end
				end
			end
		end
	end

	if angleDeg >= CONFIG.SnapAngleDeg and lockedOnSomeone then
		data.snapCount += 1
		data.suspiciousScore = math.min(100, data.suspiciousScore + 28)
	end

	if lockedOnSomeone then
		data.lockTime += dt
		if data.lockTime >= CONFIG.LockTimeThreshold then
			data.suspiciousScore = math.min(100, data.suspiciousScore + 18 * dt)
		end
	else
		data.lockTime = math.max(0, data.lockTime - dt * 1.5)
	end

	if dt > 0 and angleDeg >= CONFIG.HighTurnMinAngleDeg and (angleDeg / dt) > CONFIG.HighTurnSpeedDegPerSec then
		data.suspiciousScore = math.min(100, data.suspiciousScore + 25 * dt)
	else
		data.suspiciousScore = math.max(0, data.suspiciousScore - 3 * dt)
	end

	if data.suspiciousScore >= CONFIG.CheatThreshold then
		data.status = string.format("ВОЗМОЖЕН ЧИТ (%d%%)", math.floor(data.suspiciousScore))
	elseif data.suspiciousScore >= CONFIG.SuspiciousThreshold then
		data.status = string.format("Подозрительно (%d%%)", math.floor(data.suspiciousScore))
	else
		data.status = "Чист"
	end

	return data
end

local function createDrawingEntry()
	local boxOutline = Drawing.new("Square")
	boxOutline.Thickness = 3
	boxOutline.Filled = false
	boxOutline.Color = Color3.new(0, 0, 0)
	boxOutline.Transparency = 0.75

	local box = Drawing.new("Square")
	box.Thickness = 1.5
	box.Filled = false

	local hpOutline = Drawing.new("Line")
	hpOutline.Thickness = 4
	hpOutline.Color = Color3.new(0, 0, 0)

	local hpBar = Drawing.new("Line")
	hpBar.Thickness = 2

	local tracer = Drawing.new("Line")
	tracer.Thickness = 1.5

	local headDot = Drawing.new("Circle")
	headDot.Thickness = 1.5
	headDot.NumSides = 16
	headDot.Filled = true

	return {
		boxOutline = boxOutline,
		box = box,
		hpOutline = hpOutline,
		hpBar = hpBar,
		tracer = tracer,
		headDot = headDot,
	}
end

local function hideDrawingEntry(d)
	d.boxOutline.Visible = false
	d.box.Visible = false
	d.hpOutline.Visible = false
	d.hpBar.Visible = false
	d.tracer.Visible = false
	d.headDot.Visible = false
end

local function update2DDrawings(allChars)
	if not HAS_DRAWING then return end

	local activeSet = {}
	local viewport = camera.ViewportSize
	local tracerFrom
	if CONFIG.EspTracerOrigin == "Center" then
		tracerFrom = Vector2.new(viewport.X * 0.5, viewport.Y * 0.5)
	elseif CONFIG.EspTracerOrigin == "Mouse" then
		tracerFrom = UserInputService:GetMouseLocation()
	else
		tracerFrom = Vector2.new(viewport.X * 0.5, viewport.Y)
	end

	if CONFIG.EspEnabled and (CONFIG.EspBoxes or CONFIG.EspHealthBar or CONFIG.EspTracers or CONFIG.EspHeadDot) then
		for _, charModel in ipairs(allChars) do
			if charModel ~= player.Character and isAliveCharacter(charModel) then
				local plr = Players:GetPlayerFromCharacter(charModel)
				local isNpc = (plr == nil)
				if (plr and CONFIG.EspShowPlayers) or (isNpc and CONFIG.EspShowNpc) then
					local tRoot, tHum = getRootAndHumanoid(charModel)
					if tRoot and tHum then
						activeSet[charModel] = true
						local d = drawingObjects[charModel]
						if not d then
							d = createDrawingEntry()
							drawingObjects[charModel] = d
						end

						local head = charModel:FindFirstChild("Head")
						local topWorld = (head and head.Position + Vector3.new(0, 0.8, 0)) or (tRoot.Position + Vector3.new(0, 2.6, 0))
						local bottomWorld = tRoot.Position - Vector3.new(0, 3.0, 0)

						local topScreen, topVis = camera:WorldToViewportPoint(topWorld)
						local botScreen, botVis = camera:WorldToViewportPoint(bottomWorld)

						if topVis or botVis then
							local height = math.abs(botScreen.Y - topScreen.Y)
							local width = height * 0.55
							local x = topScreen.X - width * 0.5
							local y = topScreen.Y

							local mainColor = isNpc and CONFIG.EspNpcColor or CONFIG.EspBoxColor
							if plr then
								local info = behaviorData[plr]
								local score = info and info.suspiciousScore or 0
								if score >= CONFIG.CheatThreshold then
									mainColor = Color3.fromRGB(255, 45, 45)
								elseif score >= CONFIG.SuspiciousThreshold then
									mainColor = Color3.fromRGB(255, 190, 40)
								end
							end

							if CONFIG.EspBoxes and height > 4 then
								d.boxOutline.Position = Vector2.new(x, y)
								d.boxOutline.Size = Vector2.new(width, height)
								d.boxOutline.Visible = true

								d.box.Position = Vector2.new(x, y)
								d.box.Size = Vector2.new(width, height)
								d.box.Color = mainColor
								d.box.Visible = true
							else
								d.boxOutline.Visible = false
								d.box.Visible = false
							end

							if CONFIG.EspHealthBar and height > 4 then
								local hpRatio = math.clamp(tHum.Health / math.max(1, tHum.MaxHealth), 0, 1)
								local barX = x - 5
								local topY = y
								local botY = y + height
								local fillTopY = botY - (height * hpRatio)

								d.hpOutline.From = Vector2.new(barX, topY - 1)
								d.hpOutline.To = Vector2.new(barX, botY + 1)
								d.hpOutline.Visible = true

								d.hpBar.From = Vector2.new(barX, botY)
								d.hpBar.To = Vector2.new(barX, fillTopY)
								d.hpBar.Color = Color3.fromHSV(hpRatio * 0.33, 0.9, 1)
								d.hpBar.Visible = true
							else
								d.hpOutline.Visible = false
								d.hpBar.Visible = false
							end

							if CONFIG.EspTracers then
								d.tracer.From = tracerFrom
								d.tracer.To = Vector2.new(botScreen.X, botScreen.Y)
								d.tracer.Color = isNpc and CONFIG.EspNpcColor or CONFIG.EspTracerColor
								d.tracer.Visible = true
							else
								d.tracer.Visible = false
							end

							if CONFIG.EspHeadDot and head then
								local headPos, headVis = camera:WorldToViewportPoint(head.Position)
								if headVis then
									d.headDot.Position = Vector2.new(headPos.X, headPos.Y)
									d.headDot.Radius = math.clamp(height * 0.08, 2, 7)
									d.headDot.Color = mainColor
									d.headDot.Visible = true
								else
									d.headDot.Visible = false
								end
							else
								d.headDot.Visible = false
							end
						else
							hideDrawingEntry(d)
						end
					end
				end
			end
		end
	end

	for model, d in pairs(drawingObjects) do
		if not activeSet[model] or not isAliveCharacter(model) then
			for _, obj in pairs(d) do
				pcall(function() obj:Remove() end)
			end
			drawingObjects[model] = nil
		end
	end
end

local function updateESP(allChars, myRoot, now)
	if now - lastEspUpdateTime < CONFIG.EspUpdateInterval then return end
	lastEspUpdateTime = now

	local activeSet = {}

	if CONFIG.EspEnabled and (CONFIG.EspChams or CONFIG.EspNames) then
		for _, charModel in ipairs(allChars) do
			if charModel ~= player.Character and isAliveCharacter(charModel) then
				local plr = Players:GetPlayerFromCharacter(charModel)
				local isNpc = (plr == nil)

				if (plr and CONFIG.EspShowPlayers) or (isNpc and CONFIG.EspShowNpc) then
					local tRoot, tHum = getRootAndHumanoid(charModel)
					if tRoot and tHum then
						activeSet[charModel] = true

						local entry = espObjects[charModel]
						if not entry then
							local hl = Instance.new("Highlight")
							hl.Name = "DevESP_Highlight"
							hl.DepthMode = Enum.HighlightDepthMode.AlwaysOnTop
							hl.Parent = charModel

							local bb = Instance.new("BillboardGui")
							bb.Name = "DevESP_Tag"
							bb.Size = UDim2.new(0, 220, 0, 54)
							bb.AlwaysOnTop = true
							bb.Adornee = charModel:FindFirstChild("Head") or tRoot
							bb.Parent = charModel

							local lbl = Instance.new("TextLabel")
							lbl.Size = UDim2.new(1, 0, 1, 0)
							lbl.BackgroundTransparency = 1
							lbl.TextStrokeTransparency = 0.2
							lbl.Font = Enum.Font.GothamBold
							lbl.Parent = bb

							entry = { highlight = hl, billboard = bb, label = lbl }
							espObjects[charModel] = entry
						end

						entry.highlight.Enabled = CONFIG.EspChams
						entry.highlight.FillTransparency = CONFIG.EspFillTransparency
						entry.highlight.OutlineTransparency = CONFIG.EspOutlineTransparency

						entry.billboard.Enabled = CONFIG.EspNames
						entry.billboard.StudsOffset = Vector3.new(0, CONFIG.EspStudsOffsetY, 0)
						entry.label.TextSize = CONFIG.EspTextSize

						local dist = math.floor((tRoot.Position - myRoot.Position).Magnitude)
						local hp = math.floor(tHum.Health)

						if plr then
							local info = behaviorData[plr]
							local statusText = info and info.status or "Чист"
							local score = info and info.suspiciousScore or 0

							local color
							if score >= CONFIG.CheatThreshold then
								color = Color3.fromRGB(255, 45, 45)
							elseif score >= CONFIG.SuspiciousThreshold then
								color = Color3.fromRGB(255, 190, 40)
							else
								color = Color3.fromRGB(60, 220, 110)
							end

							local targetTag = (lockedTarget == charModel) and " [ЦЕЛЬ]" or ""

							entry.highlight.FillColor = color
							entry.highlight.OutlineColor = color
							entry.label.TextColor3 = color
							entry.label.Text = string.format(
								"%s%s [%d HP | %dm]\nНаводка: %s",
								plr.Name, targetTag, hp, dist, statusText
							)
						else
							local npcColor = CONFIG.EspNpcColor
							entry.highlight.FillColor = npcColor
							entry.highlight.OutlineColor = npcColor
							entry.label.TextColor3 = npcColor
							entry.label.Text = string.format(
								"[NPC] %s [%d HP | %dm]",
								charModel.Name, hp, dist
							)
						end
					end
				end
			end
		end
	end

	for model, entry in pairs(espObjects) do
		if not activeSet[model] or not isAliveCharacter(model) then
			if entry.highlight then entry.highlight:Destroy() end
			if entry.billboard then entry.billboard:Destroy() end
			espObjects[model] = nil
		end
	end
end
local function pickRandomMultipoint(charModel)
	local availableParts = {}
	for _, partName in ipairs(BODY_PARTS_POOL) do
		local part = charModel:FindFirstChild(partName)
		if part and part:IsA("BasePart") then
			table.insert(availableParts, part)
		end
	end

	if #availableParts == 0 then
		return nil, Vector3.zero
	end

	local chosenPart = availableParts[math.random(1, #availableParts)]
	local halfSize = chosenPart.Size * 0.5 * CONFIG.LegitMultipointScale
	local localOffset = Vector3.new(
		(math.random() * 2 - 1) * halfSize.X,
		(math.random() * 2 - 1) * halfSize.Y,
		(math.random() * 2 - 1) * halfSize.Z
	)

	return chosenPart.Name, localOffset
end

local function getClosestFovTarget(allChars)
	local mousePos = UserInputService:GetMouseLocation()
	local bestChar = nil
	local bestDistPx = CONFIG.LegitAimFov

	for _, charModel in ipairs(allChars) do
		if isValidTargetModel(charModel, CONFIG.LegitAimPlayers, CONFIG.LegitAimNPCs) then
			local root = charModel:FindFirstChild("HumanoidRootPart")
			if root then
				local screenPos, onScreen = camera:WorldToViewportPoint(root.Position)
				if onScreen and screenPos.Z > 0 then
					local distPx = (Vector2.new(screenPos.X, screenPos.Y) - mousePos).Magnitude
					if distPx <= bestDistPx then
						if not CONFIG.LegitAimWallCheck or hasLineOfSight(camera.CFrame.Position, root.Position, charModel) then
							bestDistPx = distPx
							bestChar = charModel
						end
					end
				end
			end
		end
	end

	return bestChar
end

local function updateLegitAimAssist(dt, now, allChars)
	if not CONFIG.LegitAimEnabled or CONFIG.FlickAimEnabled then
		legitCurrentTarget = nil
		return
	end

	if CONFIG.LegitAimRequireHold and not UserInputService:IsMouseButtonPressed(Enum.UserInputType.MouseButton2) then
		legitCurrentTarget = nil
		return
	end

	if not legitCurrentTarget
		or not isValidTargetModel(legitCurrentTarget, CONFIG.LegitAimPlayers, CONFIG.LegitAimNPCs) then
		legitCurrentTarget = getClosestFovTarget(allChars)
		legitNextSwitchTime = 0
	else
		local root = legitCurrentTarget:FindFirstChild("HumanoidRootPart")
		if root then
			local screenPos, onScreen = camera:WorldToViewportPoint(root.Position)
			local distPx = (Vector2.new(screenPos.X, screenPos.Y) - UserInputService:GetMouseLocation()).Magnitude
			if not onScreen or distPx > CONFIG.LegitAimFov * 1.35 then
				legitCurrentTarget = getClosestFovTarget(allChars)
				legitNextSwitchTime = 0
			end
		end
	end

	if not legitCurrentTarget then return end

	if now >= legitNextSwitchTime then
		local partName, offset = pickRandomMultipoint(legitCurrentTarget)
		if partName then
			legitCurrentPartName = partName
			legitCurrentPointOffset = offset
		end
		local jitteredDelay = (CONFIG.LegitPointHoldMs / 1000) * (0.8 + math.random() * 0.4)
		legitNextSwitchTime = now + jitteredDelay
	end

	local targetPart = legitCurrentTarget:FindFirstChild(legitCurrentPartName)
		or legitCurrentTarget:FindFirstChild("HumanoidRootPart")
	if not targetPart then return end

	local baseWorldPos = targetPart.CFrame:PointToWorldSpace(legitCurrentPointOffset)

	local jStr = CONFIG.LegitJitterStrength
	local jSpd = CONFIG.LegitJitterSpeed
	local jitterOffset = Vector3.new(
		math.sin(now * jSpd) * jStr,
		math.cos(now * (jSpd * 1.37)) * jStr,
		math.sin(now * (jSpd * 0.83)) * jStr
	)

	local finalAimPos = baseWorldPos + jitterOffset

	if CONFIG.LegitAimWallCheck and not hasLineOfSight(camera.CFrame.Position, finalAimPos, legitCurrentTarget) then
		legitNextSwitchTime = 0
		return
	end

	local currentCFrame = camera.CFrame
	local goalCFrame = CFrame.lookAt(currentCFrame.Position, finalAimPos)
	local alpha = math.clamp(CONFIG.LegitAimSmooth * (dt * 60), 0.01, 1)

	camera.CFrame = currentCFrame:Lerp(goalCFrame, alpha)
end

local function performClick(customCooldown)
	local now = os.clock()
	local cd = customCooldown or CONFIG.ClickCooldown
	if now - lastClick < cd then return end
	lastClick = now

	if type(mouse1press) == "function" and type(mouse1release) == "function" then
		mouse1press()
		task.delay(CONFIG.ClickHoldDuration, mouse1release)
	elseif type(mouse1click) == "function" then
		mouse1click()
	else
		VirtualInputManager:SendMouseButtonEvent(0, 0, 0, true, game, 1)
		task.delay(CONFIG.ClickHoldDuration, function()
			VirtualInputManager:SendMouseButtonEvent(0, 0, 0, false, game, 1)
		end)
	end
end

local function updateTriggerbot(now)
	if not CONFIG.TriggerEnabled then
		lastTriggerTarget = nil
		triggerHoverStart = 0
		return
	end

	local targetPart = nil

	if CONFIG.TriggerWallCheck then
		local mouseLocation = UserInputService:GetMouseLocation()
		local ray = camera:ViewportPointToRay(mouseLocation.X, mouseLocation.Y)
		sharedRayParams.FilterDescendantsInstances = player.Character and { player.Character } or {}
		local result = workspace:Raycast(ray.Origin, ray.Direction * 1000, sharedRayParams)
		if result and result.Instance then
			targetPart = result.Instance
		end
	else
		targetPart = mouse.Target
	end

	if not targetPart then
		lastTriggerTarget = nil
		triggerHoverStart = 0
		return
	end

	if CONFIG.TriggerHeadOnly and targetPart.Name ~= "Head" then
		lastTriggerTarget = nil
		triggerHoverStart = 0
		return
	end

	local targetModel = targetPart:FindFirstAncestorOfClass("Model")
	if not targetModel or not isValidTargetModel(targetModel, CONFIG.TriggerPlayers, CONFIG.TriggerNPCs) then
		lastTriggerTarget = nil
		triggerHoverStart = 0
		return
	end

	if lastTriggerTarget ~= targetModel then
		lastTriggerTarget = targetModel
		triggerHoverStart = now
	end

	if (now - triggerHoverStart) >= CONFIG.TriggerDelay then
		performClick(CONFIG.TriggerCooldown)
	end
end

local function applyThirdPersonNoClipCamera(hum, force)
	if not cameraConfigured or force then
		if CONFIG.LockMouseCenter then
			UserInputService.MouseBehavior = Enum.MouseBehavior.LockCenter
		else
			UserInputService.MouseBehavior = Enum.MouseBehavior.Default
		end
		if CONFIG.CameraPassThroughWalls then
			player.DevCameraOcclusionMode = Enum.DevCameraOcclusionMode.Invisicam
		else
			player.DevCameraOcclusionMode = Enum.DevCameraOcclusionMode.Zoom
		end
		player.CameraMode = Enum.CameraMode.Classic
		player.CameraMinZoomDistance = CONFIG.CameraZoom
		player.CameraMaxZoomDistance = CONFIG.CameraZoom
		cameraConfigured = true
	end

	if camera.CameraType ~= Enum.CameraType.Custom then
		camera.CameraType = Enum.CameraType.Custom
	end
	if hum and camera.CameraSubject ~= hum then
		camera.CameraSubject = hum
	end
end

local function releaseCamera()
	cameraConfigured = false
	UserInputService.MouseBehavior = Enum.MouseBehavior.Default
	player.DevCameraOcclusionMode = Enum.DevCameraOcclusionMode.Zoom
	player.CameraMinZoomDistance = CONFIG.DefaultMinZoom
	player.CameraMaxZoomDistance = CONFIG.DefaultMaxZoom
	if camera.CameraType ~= Enum.CameraType.Custom then
		camera.CameraType = Enum.CameraType.Custom
	end
	local _, hum = getRootAndHumanoid(player.Character)
	if hum and camera.CameraSubject ~= hum then
		camera.CameraSubject = hum
	end
end

local function updateSpin(root, dt)
	spinAngle = (spinAngle + CONFIG.SpinSpeed * dt) % (math.pi * 2)
	local pos = root.Position
	local vel = CONFIG.SpinPreserveVelocity and root.AssemblyLinearVelocity or nil
	root.CFrame = CFrame.new(pos) * CFrame.Angles(0, spinAngle, 0)
	if vel then
		root.AssemblyLinearVelocity = vel
	end
end

local function cleanupCooldowns(now)
	if now - lastCleanupTime < 5 then return end
	lastCleanupTime = now
	for model, expireTime in pairs(flickCooldowns) do
		if now >= expireTime or not model or not model.Parent then
			flickCooldowns[model] = nil
		end
	end
end

local function isAnyRageBodyFeatureActive()
	return CONFIG.FlickAimEnabled or CONFIG.SpinEnabled
end

local function isAnyCameraFeatureActive()
	return CONFIG.FlickAimEnabled or CONFIG.ThirdPersonEnabled
end

local function syncCharacterState()
	local _, hum = getRootAndHumanoid(player.Character)
	if not hum then return end

	hum.AutoRotate = not isAnyRageBodyFeatureActive()

	if isAnyCameraFeatureActive() then
		applyThirdPersonNoClipCamera(hum, true)
	elseif cameraConfigured then
		releaseCamera()
	end
end

local function setFlickAimEnabled(state)
	CONFIG.FlickAimEnabled = state
	if not state then
		isFlicking = false
		activeFlickTarget = nil
		lockedTarget = nil
		savedRootYawCFrame = nil
	end
	syncCharacterState()
end

local function setSpinEnabled(state)
	CONFIG.SpinEnabled = state
	syncCharacterState()
end

local function setThirdPersonEnabled(state)
	CONFIG.ThirdPersonEnabled = state
	syncCharacterState()
end

local function finishFlick(root, hum)
	if savedRootYawCFrame and root then
		root.CFrame = CFrame.new(root.Position) * savedRootYawCFrame
	end
	isFlicking = false
	activeFlickTarget = nil
	savedRootYawCFrame = nil

	if isAnyCameraFeatureActive() then
		applyThirdPersonNoClipCamera(hum, true)
	else
		releaseCamera()
	end
end

local function updateRageMovement(hum, root, dt)
	if not hum or not root then return end

	local moveDir = hum.MoveDirection
	local isMoving = moveDir.Magnitude > 0.05

	if CONFIG.BhopEnabled then
		local state = hum:GetState()
		local isGrounded = (hum.FloorMaterial ~= Enum.Material.Air)
			and (state ~= Enum.HumanoidStateType.Jumping)
			and (state ~= Enum.HumanoidStateType.Freefall)

		if not isMoving and CONFIG.BhopResetOnStop then
			currentBhopSpeed = CONFIG.BhopMinSpeed
		end

		if CONFIG.BhopAutoJump and isGrounded and isMoving and UserInputService:IsKeyDown(Enum.KeyCode.Space) then
			hum:ChangeState(Enum.HumanoidStateType.Jumping)
		end

		if wasGroundedLastFrame and not isGrounded and isMoving then
			currentBhopSpeed = math.clamp(
				currentBhopSpeed + CONFIG.BhopIncrement,
				CONFIG.BhopMinSpeed,
				CONFIG.BhopMaxSpeed
			)
		end

		wasGroundedLastFrame = isGrounded
	else
		currentBhopSpeed = CONFIG.BhopMinSpeed
		wasGroundedLastFrame = true
	end

	local targetSpeed = nil
	if CONFIG.SpeedEnabled and CONFIG.BhopEnabled then
		targetSpeed = math.max(CONFIG.SpeedValue, currentBhopSpeed)
	elseif CONFIG.SpeedEnabled then
		targetSpeed = CONFIG.SpeedValue
	elseif CONFIG.BhopEnabled then
		targetSpeed = currentBhopSpeed
	end

	if targetSpeed then
		speedWasActive = true
		if CONFIG.SpeedMethod == "CFrame" and isMoving then
			hum.WalkSpeed = DEFAULT_WALK_SPEED
			local extraSpeed = math.max(0, targetSpeed - DEFAULT_WALK_SPEED)
			root.CFrame = root.CFrame + (moveDir.Unit * extraSpeed * dt)
		else
			hum.WalkSpeed = targetSpeed
		end
	elseif speedWasActive then
		hum.WalkSpeed = DEFAULT_WALK_SPEED
		speedWasActive = false
	end
end

Players.PlayerRemoving:Connect(function(plr)
	if plr.Character and lockedTarget == plr.Character then
		lockedTarget = nil
	end
	behaviorData[plr] = nil
end)

RunService.RenderStepped:Connect(function(dt)
	local char = player.Character
	local root, hum = getRootAndHumanoid(char)
	if not root or not hum then return end

	local now = os.clock()
	cleanupCooldowns(now)
	updateRageMovement(hum, root, dt)

	if CONFIG.CustomFovEnabled and camera.FieldOfView ~= CONFIG.CustomFov then
		camera.FieldOfView = CONFIG.CustomFov
	end

	local allChars = getAllLiveCharacters(now)

	for _, plr in ipairs(Players:GetPlayers()) do
		updatePlayerAimAnalysis(plr, dt, allChars)
	end

	updateESP(allChars, root, now)
	update2DDrawings(allChars)
	updateTriggerbot(now)
	updateLegitAimAssist(dt, now, allChars)

	local needNoAutoRotate = isAnyRageBodyFeatureActive()
	if hum.AutoRotate == needNoAutoRotate then
		hum.AutoRotate = not needNoAutoRotate
	end

	if CONFIG.FlickAimEnabled and isFlicking then
		if now >= flickEndTime or not isAliveCharacter(activeFlickTarget) then
			if activeFlickTarget and not isAliveCharacter(activeFlickTarget) and lockedTarget == activeFlickTarget then
				lockedTarget = nil
			end
			finishFlick(root, hum)
		else
			local tHead = activeFlickTarget:FindFirstChild("Head")
			local tRoot = activeFlickTarget:FindFirstChild("HumanoidRootPart")
			if tHead or tRoot then
				local aimPos = getAimPoint(activeFlickTarget, tRoot)
				local bodyTarget = Vector3.new(aimPos.X, root.Position.Y, aimPos.Z)
				root.CFrame = CFrame.lookAt(root.Position, bodyTarget)

				if camera.CameraType ~= Enum.CameraType.Scriptable then
					camera.CameraType = Enum.CameraType.Scriptable
				end
				local eyePos = root.Position + Vector3.new(0, 1.5, 0)
				local camPos = eyePos - ((aimPos - eyePos).Unit * CONFIG.FlickCamBackDist) + Vector3.new(0, CONFIG.FlickCamHeight - 1.5, 0)
				camera.CFrame = CFrame.lookAt(camPos, aimPos)
			end
		end
		applyFakeLookDown(char)
		return
	elseif isFlicking and not CONFIG.FlickAimEnabled then
		finishFlick(root, hum)
	end

	if isAnyCameraFeatureActive() then
		applyThirdPersonNoClipCamera(hum, false)
	elseif cameraConfigured then
		releaseCamera()
	end

	local flickTriggered = false
	if CONFIG.FlickAimEnabled then
		local targetModel, targetRoot = getBestTarget(root, allChars, now)
		if targetModel and targetRoot and isAliveCharacter(targetModel) then
			savedRootYawCFrame = root.CFrame.Rotation

			local aimPos = getAimPoint(targetModel, targetRoot)
			local bodyTarget = Vector3.new(aimPos.X, root.Position.Y, aimPos.Z)
			root.CFrame = CFrame.lookAt(root.Position, bodyTarget)

			camera.CameraType = Enum.CameraType.Scriptable
			local eyePos = root.Position + Vector3.new(0, 1.5, 0)
			local camPos = eyePos - ((aimPos - eyePos).Unit * CONFIG.FlickCamBackDist) + Vector3.new(0, CONFIG.FlickCamHeight - 1.5, 0)
			camera.CFrame = CFrame.lookAt(camPos, aimPos)

			performClick(CONFIG.ClickCooldown)

			activeFlickTarget = targetModel
			flickCooldowns[targetModel] = now + CONFIG.FlickCooldownPerTarget
			flickEndTime = now + CONFIG.FlickReturnDelay
			isFlicking = true
			flickTriggered = true
		end
	end

	if not flickTriggered and CONFIG.SpinEnabled then
		updateSpin(root, dt)
	end

	applyFakeLookDown(char)
end)

player.CharacterAdded:Connect(function(char)
	isFlicking = false
	activeFlickTarget = nil
	lockedTarget = nil
	savedRootYawCFrame = nil
	cameraConfigured = false
	lastNpcScanTime = 0

	local hum = char:WaitForChild("Humanoid", 3)
	if hum then
		syncCharacterState()
	end
end)
local CONFIG_FOLDER = "FlickSuiteConfigs"
local currentConfigName = "default"

local function ensureConfigFolder()
	if type(isfolder) == "function" and type(makefolder) == "function" then
		if not isfolder(CONFIG_FOLDER) then
			makefolder(CONFIG_FOLDER)
		end
		return true
	end
	return false
end

local function sanitizeName(name)
	local clean = tostring(name or ""):gsub("[^%w_%-]", "")
	return (clean ~= "") and clean or "default"
end

local function serializeConfig()
	local data = {}
	for k, v in pairs(CONFIG) do
		local t = typeof(v)
		if t == "number" then
			data[k] = (v == math.huge) and "INF" or v
		elseif t == "boolean" or t == "string" then
			data[k] = v
		elseif t == "Color3" then
			data[k] = { __color3 = true, r = v.R, g = v.G, b = v.B }
		end
	end
	return HttpService:JSONEncode(data)
end

local function applySerializedConfig(rawJson)
	local ok, decoded = pcall(function()
		return HttpService:JSONDecode(rawJson)
	end)
	if not ok or type(decoded) ~= "table" then
		return false, "Повреждённый JSON"
	end

	for k, v in pairs(decoded) do
		if CONFIG[k] ~= nil then
			if v == "INF" then
				CONFIG[k] = math.huge
			elseif type(v) == "table" and v.__color3 then
				CONFIG[k] = Color3.new(v.r or 1, v.g or 1, v.b or 1)
			else
				CONFIG[k] = v
			end
		end
	end

	FAKE_DOWN_ANGLE_RAD = math.rad(CONFIG.FakeDownAngleDeg)
	syncCharacterState()
	cameraConfigured = false
	return true
end

local function saveConfigToFile(name)
	name = sanitizeName(name)
	if not ensureConfigFolder() or type(writefile) ~= "function" then
		return false, "Файловая система не поддерживается"
	end
	local ok, encoded = pcall(serializeConfig)
	if not ok then
		return false, "Ошибка кодирования"
	end
	writefile(CONFIG_FOLDER .. "/" .. name .. ".json", encoded)
	return true, name
end

local function loadConfigFromFile(name)
	name = sanitizeName(name)
	local path = CONFIG_FOLDER .. "/" .. name .. ".json"
	if type(isfile) ~= "function" or type(readfile) ~= "function" or not isfile(path) then
		return false, "Файл конфига не найден"
	end
	local success, err = applySerializedConfig(readfile(path))
	if not success then
		return false, err
	end
	return true, name
end

local function deleteConfigFile(name)
	name = sanitizeName(name)
	local path = CONFIG_FOLDER .. "/" .. name .. ".json"
	if type(isfile) == "function" and type(delfile) == "function" and isfile(path) then
		delfile(path)
		return true
	end
	return false
end

local function getSavedConfigNames()
	if not ensureConfigFolder() or type(listfiles) ~= "function" then
		return {}
	end
	local names = {}
	for _, filePath in ipairs(listfiles(CONFIG_FOLDER)) do
		local fileName = filePath:match("([^/\\]+)%.json$")
		if fileName then
			table.insert(names, fileName)
		end
	end
	return names
end

task.spawn(function()
	local ok, uiLoader = pcall(function()
		return loadstring(game:HttpGet('https://raw.githubusercontent.com/topitbopit/dollarware/main/library.lua'))
	end)
	if not ok or type(uiLoader) ~= "function" then
		warn("Не удалось загрузить Dollarware UI")
		return
	end

	local ui = uiLoader({
		rounding = false,
		theme = 'cherry',
		smoothDragging = false
	})

	ui.autoDisableToggles = true

	local window = ui.newWindow({
		text = 'Flick & Legit Suite',
		resize = true,
		size = Vector2.new(580, 460),
		position = nil
	})

	-- ========================================================================
	-- 1. RAGE
	-- ========================================================================
	local rageMenu = window:addMenu({ text = 'Rage' })
	do
		local flickAimSec = rageMenu:addSection({
			text = 'Flick Aimbot',
			side = 'left',
			showMinButton = true
		})
		do
			local flickToggle = flickAimSec:addToggle({
				text = 'Enable Flick Aim',
				state = CONFIG.FlickAimEnabled
			})
			flickToggle:bindToEvent('onToggle', function(val)
				setFlickAimEnabled(val)
			end)

			local flickKey = flickAimSec:addHotkey({ text = 'Flick Aim Key' })
			flickKey:setHotkey(Enum.KeyCode.LeftAlt)
			flickKey:linkToControl(flickToggle)

			flickAimSec:addToggle({ text = 'Target Players', state = CONFIG.TargetPlayers }):bindToEvent('onToggle', function(val)
				CONFIG.TargetPlayers = val
			end)

			flickAimSec:addToggle({ text = 'Target NPCs', state = CONFIG.TargetNPCs }):bindToEvent('onToggle', function(val)
				CONFIG.TargetNPCs = val
			end)

			flickAimSec:addToggle({ text = 'Wall Check (LOS)', state = CONFIG.LineOfSightCheck }):bindToEvent('onToggle', function(val)
				CONFIG.LineOfSightCheck = val
			end)

			flickAimSec:addToggle({ text = 'Ignore ForceField', state = CONFIG.IgnoreForceField }):bindToEvent('onToggle', function(val)
				CONFIG.IgnoreForceField = val
			end)

			flickAimSec:addSlider({ text = 'Max Range (0 = Inf)', min = 0, max = 1000, step = 5, val = 0 }, function(val)
				CONFIG.MaxRange = (val == 0) and math.huge or val
			end)

			flickAimSec:addSlider({ text = 'Head Y Offset', min = -2, max = 2, step = 0.05, val = CONFIG.HeadOffsetY }, function(val)
				CONFIG.HeadOffsetY = val
			end)

			flickAimSec:addSlider({ text = 'Click Cooldown (s)', min = 0.05, max = 2.0, step = 0.05, val = CONFIG.ClickCooldown }, function(val)
				CONFIG.ClickCooldown = val
			end)

			flickAimSec:addSlider({ text = 'Flick Return Delay (s)', min = 0.05, max = 1.5, step = 0.05, val = CONFIG.FlickReturnDelay }, function(val)
				CONFIG.FlickReturnDelay = val
			end)

			flickAimSec:addSlider({ text = 'Target Cooldown (s)', min = 0.1, max = 5.0, step = 0.1, val = CONFIG.FlickCooldownPerTarget }, function(val)
				CONFIG.FlickCooldownPerTarget = val
			end)

			flickAimSec:addButton({ text = 'Reset Target Cooldowns', style = 'large' }, function()
				table.clear(flickCooldowns)
				lockedTarget = nil
				ui.notify({ title = 'Rage', message = 'Кулдауны целей очищены', duration = 2 })
			end)
		end

		local spinSec = rageMenu:addSection({
			text = 'Spinbot & Anti-Aim',
			side = 'right',
			showMinButton = true
		})
		do
			local spinToggle = spinSec:addToggle({
				text = 'Enable Spinbot',
				state = CONFIG.SpinEnabled
			})
			spinToggle:bindToEvent('onToggle', function(val)
				setSpinEnabled(val)
			end)

			local spinKey = spinSec:addHotkey({ text = 'Spinbot Key' })
			spinKey:setHotkey(Enum.KeyCode.V)
			spinKey:linkToControl(spinToggle)

			spinSec:addSlider({ text = 'Spin Speed', min = 0, max = 150, step = 1, val = CONFIG.SpinSpeed }, function(val)
				CONFIG.SpinSpeed = val
			end)

			spinSec:addToggle({ text = 'Preserve Velocity', state = CONFIG.SpinPreserveVelocity }):bindToEvent('onToggle', function(val)
				CONFIG.SpinPreserveVelocity = val
			end)

			spinSec:addToggle({ text = 'Fake Look Down', state = CONFIG.FakeLookDown }):bindToEvent('onToggle', function(val)
				CONFIG.FakeLookDown = val
			end)

			spinSec:addSlider({ text = 'Fake Down Angle', min = 0, max = 90, step = 1, val = CONFIG.FakeDownAngleDeg }, function(val)
				CONFIG.FakeDownAngleDeg = val
				FAKE_DOWN_ANGLE_RAD = math.rad(val)
			end)

			spinSec:addToggle({ text = 'Force Third Person', state = CONFIG.ThirdPersonEnabled }):bindToEvent('onToggle', function(val)
				setThirdPersonEnabled(val)
			end)
		end

		local moveSec = rageMenu:addSection({
			text = 'Speed & BunnyHop',
			side = 'auto',
			showMinButton = true
		})
		do
			local speedToggle = moveSec:addToggle({
				text = 'Enable Speed',
				state = CONFIG.SpeedEnabled
			})
			speedToggle:bindToEvent('onToggle', function(val)
				CONFIG.SpeedEnabled = val
			end)

			local speedKey = moveSec:addHotkey({ text = 'Speed Key' })
			speedKey:setHotkey(Enum.KeyCode.Z)
			speedKey:linkToControl(speedToggle)

			moveSec:addSlider({
				text = 'Speed Value',
				min = 16,
				max = 200,
				step = 1,
				val = CONFIG.SpeedValue
			}, function(val)
				CONFIG.SpeedValue = val
			end)

			local speedModeBtn
			speedModeBtn = moveSec:addButton({
				text = 'Speed Mode: ' .. CONFIG.SpeedMethod,
				style = 'small'
			}, function()
				CONFIG.SpeedMethod = (CONFIG.SpeedMethod == "WalkSpeed") and "CFrame" or "WalkSpeed"
				speedModeBtn:setText('Speed Mode: ' .. CONFIG.SpeedMethod)
			end)

			local bhopToggle = moveSec:addToggle({
				text = 'Enable BunnyHop',
				state = CONFIG.BhopEnabled
			})
			bhopToggle:bindToEvent('onToggle', function(val)
				CONFIG.BhopEnabled = val
				currentBhopSpeed = CONFIG.BhopMinSpeed
			end)

			local bhopKey = moveSec:addHotkey({ text = 'Bhop Key' })
			bhopKey:setHotkey(Enum.KeyCode.B)
			bhopKey:linkToControl(bhopToggle)

			moveSec:addSlider({
				text = 'Bhop Min Speed',
				min = 16,
				max = 100,
				step = 1,
				val = CONFIG.BhopMinSpeed
			}, function(val)
				CONFIG.BhopMinSpeed = val
				if CONFIG.BhopMaxSpeed < val then
					CONFIG.BhopMaxSpeed = val
				end
				currentBhopSpeed = math.max(currentBhopSpeed, val)
			end)

			moveSec:addSlider({
				text = 'Bhop Max Speed',
				min = 20,
				max = 250,
				step = 1,
				val = CONFIG.BhopMaxSpeed
			}, function(val)
				CONFIG.BhopMaxSpeed = math.max(val, CONFIG.BhopMinSpeed)
			end)

			moveSec:addSlider({
				text = 'Gain Per Jump',
				min = 0.5,
				max = 20,
				step = 0.5,
				val = CONFIG.BhopIncrement
			}, function(val)
				CONFIG.BhopIncrement = val
			end)

			moveSec:addToggle({
				text = 'Bhop Auto Jump (Space)',
				state = CONFIG.BhopAutoJump
			}):bindToEvent('onToggle', function(val)
				CONFIG.BhopAutoJump = val
			end)

			moveSec:addToggle({
				text = 'Reset Speed On Stop',
				state = CONFIG.BhopResetOnStop
			}):bindToEvent('onToggle', function(val)
				CONFIG.BhopResetOnStop = val
			end)
		end
	end

	-- ========================================================================
	-- 2. LEGIT
	-- ========================================================================
	local legitMenu = window:addMenu({ text = 'Legit' })
	do
		local triggerSec = legitMenu:addSection({
			text = 'Triggerbot',
			side = 'left',
			showMinButton = true
		})
		do
			local trigToggle = triggerSec:addToggle({
				text = 'Enable Triggerbot',
				state = CONFIG.TriggerEnabled
			})
			trigToggle:bindToEvent('onToggle', function(val)
				CONFIG.TriggerEnabled = val
			end)

			local trigKey = triggerSec:addHotkey({ text = 'Trigger Hotkey' })
			trigKey:setHotkey(Enum.KeyCode.X)
			trigKey:linkToControl(trigToggle)

			triggerSec:addToggle({ text = 'Target Players', state = CONFIG.TriggerPlayers }):bindToEvent('onToggle', function(val)
				CONFIG.TriggerPlayers = val
			end)

			triggerSec:addToggle({ text = 'Target NPCs', state = CONFIG.TriggerNPCs }):bindToEvent('onToggle', function(val)
				CONFIG.TriggerNPCs = val
			end)

			triggerSec:addToggle({ text = 'Head Only', state = CONFIG.TriggerHeadOnly }):bindToEvent('onToggle', function(val)
				CONFIG.TriggerHeadOnly = val
			end)

			triggerSec:addToggle({ text = 'Wall Check', state = CONFIG.TriggerWallCheck }):bindToEvent('onToggle', function(val)
				CONFIG.TriggerWallCheck = val
			end)

			triggerSec:addSlider({ text = 'Reaction Delay (s)', min = 0, max = 0.5, step = 0.01, val = CONFIG.TriggerDelay }, function(val)
				CONFIG.TriggerDelay = val
			end)

			triggerSec:addSlider({ text = 'Shot Cooldown (s)', min = 0.05, max = 1.5, step = 0.05, val = CONFIG.TriggerCooldown }, function(val)
				CONFIG.TriggerCooldown = val
			end)
		end

		local legitAimSec = legitMenu:addSection({
			text = 'Aim Assist (Multipoint)',
			side = 'right',
			showMinButton = true
		})
		do
			local legitAimToggle = legitAimSec:addToggle({
				text = 'Enable Aim Assist',
				state = CONFIG.LegitAimEnabled
			})
			legitAimToggle:bindToEvent('onToggle', function(val)
				CONFIG.LegitAimEnabled = val
			end)

			local legitAimKey = legitAimSec:addHotkey({ text = 'Aim Assist Key' })
			legitAimKey:setHotkey(Enum.KeyCode.C)
			legitAimKey:linkToControl(legitAimToggle)

			legitAimSec:addToggle({
				text = 'Hold RMB to Aim',
				state = CONFIG.LegitAimRequireHold
			}):bindToEvent('onToggle', function(val)
				CONFIG.LegitAimRequireHold = val
			end)

			legitAimSec:addToggle({
				text = 'Target Players',
				state = CONFIG.LegitAimPlayers
			}):bindToEvent('onToggle', function(val)
				CONFIG.LegitAimPlayers = val
			end)

			legitAimSec:addToggle({
				text = 'Target NPCs',
				state = CONFIG.LegitAimNPCs
			}):bindToEvent('onToggle', function(val)
				CONFIG.LegitAimNPCs = val
			end)

			legitAimSec:addToggle({
				text = 'Wall Check',
				state = CONFIG.LegitAimWallCheck
			}):bindToEvent('onToggle', function(val)
				CONFIG.LegitAimWallCheck = val
			end)

			legitAimSec:addSlider({
				text = 'FOV Radius (px)',
				min = 20,
				max = 500,
				step = 5,
				val = CONFIG.LegitAimFov
			}, function(val)
				CONFIG.LegitAimFov = val
			end)

			legitAimSec:addSlider({
				text = 'Smoothness',
				min = 0.02,
				max = 1.0,
				step = 0.02,
				val = CONFIG.LegitAimSmooth
			}, function(val)
				CONFIG.LegitAimSmooth = val
			end)

			legitAimSec:addSlider({
				text = 'Multipoint Scale',
				min = 0,
				max = 1.0,
				step = 0.05,
				val = CONFIG.LegitMultipointScale
			}, function(val)
				CONFIG.LegitMultipointScale = val
			end)

			legitAimSec:addSlider({
				text = 'Point Hold Delay (ms)',
				min = 10,
				max = 500,
				step = 5,
				val = CONFIG.LegitPointHoldMs
			}, function(val)
				CONFIG.LegitPointHoldMs = val
			end)

			legitAimSec:addSlider({
				text = 'Jitter Strength',
				min = 0,
				max = 0.6,
				step = 0.02,
				val = CONFIG.LegitJitterStrength
			}, function(val)
				CONFIG.LegitJitterStrength = val
			end)

			legitAimSec:addSlider({
				text = 'Jitter Speed',
				min = 5,
				max = 80,
				step = 1,
				val = CONFIG.LegitJitterSpeed
			}, function(val)
				CONFIG.LegitJitterSpeed = val
			end)
		end
	end

	-- ========================================================================
	-- 3. VISUALS
	-- ========================================================================
	local visualsMenu = window:addMenu({ text = 'Visuals' })
	do
		local espSec = visualsMenu:addSection({
			text = 'ESP & Overlay',
			side = 'left',
			showMinButton = true
		})
		do
			local espToggle = espSec:addToggle({
				text = 'Enable ESP',
				state = CONFIG.EspEnabled
			})
			espToggle:bindToEvent('onToggle', function(val)
				CONFIG.EspEnabled = val
			end)

			local espKey = espSec:addHotkey({ text = 'ESP Hotkey' })
			espKey:setHotkey(Enum.KeyCode.RightControl)
			espKey:linkToControl(espToggle)

			espSec:addToggle({ text = 'Show Players', state = CONFIG.EspShowPlayers }):bindToEvent('onToggle', function(val)
				CONFIG.EspShowPlayers = val
			end)

			espSec:addToggle({ text = 'Show NPCs', state = CONFIG.EspShowNpc }):bindToEvent('onToggle', function(val)
				CONFIG.EspShowNpc = val
			end)

			espSec:addToggle({ text = '2D Box ESP', state = CONFIG.EspBoxes }):bindToEvent('onToggle', function(val)
				CONFIG.EspBoxes = val
			end)

			espSec:addToggle({ text = 'Health Bar', state = CONFIG.EspHealthBar }):bindToEvent('onToggle', function(val)
				CONFIG.EspHealthBar = val
			end)

			espSec:addToggle({ text = 'Tracers (Lines)', state = CONFIG.EspTracers }):bindToEvent('onToggle', function(val)
				CONFIG.EspTracers = val
			end)

			local tracerOriginBtn
			tracerOriginBtn = espSec:addButton({ text = 'Tracer Origin: Bottom', style = 'small' }, function()
				if CONFIG.EspTracerOrigin == "Bottom" then
					CONFIG.EspTracerOrigin = "Center"
				elseif CONFIG.EspTracerOrigin == "Center" then
					CONFIG.EspTracerOrigin = "Mouse"
				else
					CONFIG.EspTracerOrigin = "Bottom"
				end
				tracerOriginBtn:setText('Tracer Origin: ' .. CONFIG.EspTracerOrigin)
			end)

			espSec:addToggle({ text = 'Head Dot', state = CONFIG.EspHeadDot }):bindToEvent('onToggle', function(val)
				CONFIG.EspHeadDot = val
			end)

			espSec:addToggle({ text = 'Chams (Highlight)', state = CONFIG.EspChams }):bindToEvent('onToggle', function(val)
				CONFIG.EspChams = val
			end)

			espSec:addToggle({ text = 'Names & Distance', state = CONFIG.EspNames }):bindToEvent('onToggle', function(val)
				CONFIG.EspNames = val
			end)

			espSec:addColorPicker({ text = 'Box & Head Color', color = CONFIG.EspBoxColor }, function(c)
				CONFIG.EspBoxColor = c
			end)

			espSec:addColorPicker({ text = 'Tracer Color', color = CONFIG.EspTracerColor }, function(c)
				CONFIG.EspTracerColor = c
			end)

			espSec:addColorPicker({ text = 'NPC Color', color = CONFIG.EspNpcColor }, function(c)
				CONFIG.EspNpcColor = c
			end)

			espSec:addSlider({ text = 'Chams Fill Transp.', min = 0, max = 1, step = 0.05, val = CONFIG.EspFillTransparency }, function(val)
				CONFIG.EspFillTransparency = val
			end)

			espSec:addSlider({ text = 'Text Size', min = 8, max = 24, step = 1, val = CONFIG.EspTextSize }, function(val)
				CONFIG.EspTextSize = val
			end)
		end

		local detectorSec = visualsMenu:addSection({
			text = 'Aim Detector',
			side = 'right',
			showMinButton = true
		})
		do
			detectorSec:addToggle({ text = 'Enable Aim Analysis', state = CONFIG.AimAnalysisEnabled }):bindToEvent('onToggle', function(val)
				CONFIG.AimAnalysisEnabled = val
			end)

			detectorSec:addSlider({ text = 'Snap Angle', min = 1, max = 45, step = 1, val = CONFIG.SnapAngleDeg }, function(val)
				CONFIG.SnapAngleDeg = val
			end)

			detectorSec:addSlider({ text = 'Lock FOV', min = 1, max = 25, step = 0.5, val = CONFIG.LockFovDeg }, function(val)
				CONFIG.LockFovDeg = val
			end)

			detectorSec:addSlider({ text = 'Suspicious Threshold', min = 10, max = 90, step = 1, val = CONFIG.SuspiciousThreshold }, function(val)
				CONFIG.SuspiciousThreshold = val
			end)

			detectorSec:addSlider({ text = 'Cheat Threshold', min = 20, max = 100, step = 1, val = CONFIG.CheatThreshold }, function(val)
				CONFIG.CheatThreshold = val
			end)
		end
	end

	-- ========================================================================
	-- 4. CAMERA
	-- ========================================================================
	local cameraMenu = window:addMenu({ text = 'Camera' })
	do
		local camSec = cameraMenu:addSection({
			text = 'Third Person & Flick Cam',
			side = 'left',
			showMinButton = true
		})
		do
			camSec:addSlider({ text = 'Third Person Zoom', min = 1, max = 50, step = 0.5, val = CONFIG.CameraZoom }, function(val)
				CONFIG.CameraZoom = val
				if isAnyCameraFeatureActive() then cameraConfigured = false end
			end)

			camSec:addToggle({ text = 'Pass Through Walls', state = CONFIG.CameraPassThroughWalls }):bindToEvent('onToggle', function(val)
				CONFIG.CameraPassThroughWalls = val
				if isAnyCameraFeatureActive() then cameraConfigured = false end
			end)

			camSec:addToggle({ text = 'Lock Mouse Center', state = CONFIG.LockMouseCenter }):bindToEvent('onToggle', function(val)
				CONFIG.LockMouseCenter = val
				if isAnyCameraFeatureActive() then cameraConfigured = false end
			end)

			camSec:addSlider({ text = 'Flick Cam Height', min = 0, max = 10, step = 0.2, val = CONFIG.FlickCamHeight }, function(val)
				CONFIG.FlickCamHeight = val
			end)

			camSec:addSlider({ text = 'Flick Cam Back Dist', min = 1, max = 20, step = 0.5, val = CONFIG.FlickCamBackDist }, function(val)
				CONFIG.FlickCamBackDist = val
			end)
		end

		local viewSec = cameraMenu:addSection({
			text = 'Field of View',
			side = 'right',
			showMinButton = true
		})
		do
			viewSec:addToggle({ text = 'Enable Custom FOV', state = CONFIG.CustomFovEnabled }):bindToEvent('onToggle', function(val)
				CONFIG.CustomFovEnabled = val
				if not val then
					camera.FieldOfView = 70
				end
			end)

			viewSec:addSlider({ text = 'FOV Value', min = 30, max = 120, step = 1, val = CONFIG.CustomFov }, function(val)
				CONFIG.CustomFov = val
			end)
		end
	end

	-- ========================================================================
	-- 5. CONFIGS
	-- ========================================================================
	local configsMenu = window:addMenu({ text = 'Configs' })
	do
		local manageSec = configsMenu:addSection({
			text = 'Profile Manager',
			side = 'left',
			showMinButton = true
		})
		local listSec = configsMenu:addSection({
			text = 'Saved Profiles',
			side = 'right',
			showMinButton = true
		})

		local statusLabel = manageSec:addLabel({ text = 'Selected: default' })
		local filesLabel = listSec:addLabel({ text = 'Files: none' })

		local function refreshFilesLabel()
			local files = getSavedConfigNames()
			if #files > 0 then
				filesLabel:setText('Files: ' .. table.concat(files, ', '))
			else
				filesLabel:setText('Files: none')
			end
		end
		refreshFilesLabel()

		manageSec:addTextbox({ text = 'Profile Name' }):bindToEvent('onFocusLost', function(text)
			currentConfigName = sanitizeName(text)
			statusLabel:setText('Selected: ' .. currentConfigName)
		end)

		manageSec:addButton({ text = 'Save Config', style = 'large' }, function()
			local success, msg = saveConfigToFile(currentConfigName)
			if success then
				statusLabel:setText('Saved: ' .. msg)
				refreshFilesLabel()
				ui.notify({ title = 'Configs', message = 'Профиль "' .. msg .. '" сохранён', duration = 3 })
			else
				ui.notify({ title = 'Configs Error', message = msg, duration = 3 })
			end
		end)

		manageSec:addButton({ text = 'Load Config', style = 'large' }, function()
			local success, msg = loadConfigFromFile(currentConfigName)
			if success then
				statusLabel:setText('Loaded: ' .. msg)
				ui.notify({ title = 'Configs', message = 'Профиль "' .. msg .. '" загружен', duration = 3 })
			else
				ui.notify({ title = 'Configs Error', message = msg, duration = 3 })
			end
		end)

		manageSec:addButton({ text = 'Delete Config', style = 'small' }, function()
			if deleteConfigFile(currentConfigName) then
				statusLabel:setText('Deleted: ' .. currentConfigName)
				refreshFilesLabel()
				ui.notify({ title = 'Configs', message = 'Профиль "' .. currentConfigName .. '" удалён', duration = 3 })
			else
				ui.notify({ title = 'Configs', message = 'Файл не найден', duration = 2 })
			end
		end)

		listSec:addButton({ text = 'Refresh File List', style = 'small' }, function()
			refreshFilesLabel()
		end)

		listSec:addButton({ text = 'Copy JSON to Clipboard', style = 'large' }, function()
			if type(setclipboard) == "function" then
				setclipboard(serializeConfig())
				ui.notify({ title = 'Configs', message = 'JSON конфига скопирован в буфер', duration = 3 })
			end
		end)

		listSec:addTextbox({ text = 'Import JSON String' }):bindToEvent('onFocusLost', function(jsonText)
			if jsonText and #jsonText > 2 then
				local okImport, err = applySerializedConfig(jsonText)
				if okImport then
					ui.notify({ title = 'Configs', message = 'Конфиг импортирован из текста', duration = 3 })
				else
					ui.notify({ title = 'Configs Error', message = err or 'Неверный формат', duration = 3 })
				end
			end
		end)
	end
end)
